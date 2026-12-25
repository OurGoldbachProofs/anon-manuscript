import AlgebraicLifting.CharTwo.Support

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Directed
open Matrix Finset AlgebraicLifting.CharTwo.Frequency
open scoped Classical
variable {ι K : Type} [Fintype ι] [Field K]
open AlgebraicLifting.CharTwo.Graph (A pair quadric graphQuadric graphDisjoint)

namespace Net
variable (D : Net ι K)
open Model

theorem obstruction (h : ¬DAG D.W D.e) :
    ∃ S : Finset ι, S.Nonempty ∧ (∀ i ∈ S, D.e i = 0) ∧
    ∃ p : ↥S → ↥S, (∀ i, D.W (p i) i ≠ 0) ∧
    ∀ i j : ↥S, j ≠ i → D.W (p i) j = 0 := by
  classical
  unfold DAG at h
  push Not at h
  let bad := fun S : Finset ι => (∀ i ∈ S, D.e i = 0) ∧ S.Nonempty ∧
    (∀ j ∈ S, ∃ l ∈ S, D.W l j ≠ 0)
  have hex : (univ.filter bad).Nonempty := by
    obtain ⟨B,hB,hne,hw⟩ := h
    exact ⟨B,mem_filter.mpr ⟨mem_univ _,hB,hne,hw⟩⟩
  obtain ⟨S,hs,hm⟩ := exists_min_image _ Finset.card hex
  obtain ⟨_,hlow,hne,hw⟩ := mem_filter.mp hs
  have each (l : ↥S) : ∃ j : ↥S, ∀ a : ↥S, D.W a j ≠ 0 → a = l := by
    by_contra! hn
    let T := S.erase l.val
    have ht (j : ↥S) : ∃ i ∈ T, D.W i j ≠ 0 := by
      obtain ⟨a,ha,he⟩ := hn j
      exact ⟨a,mem_erase.mpr ⟨mt Subtype.ext he,a.property⟩,ha⟩
    obtain ⟨a,ha,_⟩ := ht l
    have hb : bad T := ⟨fun i hi => hlow i (mem_of_mem_erase hi), ⟨a,ha⟩,
      fun j hj => ht ⟨j,mem_of_mem_erase hj⟩⟩
    exact (Nat.not_le_of_lt (card_lt_card (erase_ssubset l.property)))
      (hm T (mem_filter.mpr ⟨mem_univ _,hb⟩))
  choose c hc using each
  have hi : Function.Injective c := by
    intro i j he
    obtain ⟨a,ha,hw'⟩ := hw (c i) (c i).property
    have hh := hc i ⟨a,ha⟩ hw'
    rw [he] at hw'
    exact hh.symm.trans (hc j ⟨a,ha⟩ hw')
  have hb : Function.Bijective c := (Finite.injective_iff_bijective).mp hi
  let p := (Equiv.ofBijective c hb).symm
  have hcp (j : ↥S) : c (p j) = j := (Equiv.ofBijective c hb).apply_symm_apply j
  have hp (j a : ↥S) (h' : D.W a j ≠ 0) : a = p j :=
    hc (p j) a (by rwa [hcp])
  refine ⟨S,hne,hlow,p,?_,?_⟩
  · intro i
    obtain ⟨a,ha,h'⟩ := hw i i.property
    rw [← hp i ⟨a,ha⟩ h']
    exact h'
  · intro i j hj
    by_contra h'
    exact hj (p.injective (hp j (p i) h').symm)

variable [DecidableEq ι] (S : Finset ι) (p : ↥S → ↥S)

abbrev Rest (S : Finset ι) := {i // i ∉ S}
def solve (i : ι) (j : Rest S) :=
  if h : i ∈ S then -(D.W (p ⟨i,h⟩) i)⁻¹ * D.W (p ⟨i,h⟩) j
  else if j.val = i then 1 else 0

def reduced : Net (Rest S) K where
  W := Matrix.of fun i j => ∑ l, D.W i l * D.solve S p l j
  e i := D.e i
  C i := D.C i
  flag i := D.flag i
  symp i := D.symp i

theorem express (low : ∀ i ∈ S, D.e i = 0) (hp : ∀ i, D.W (p i) i ≠ 0)
    (hz : ∀ i j : ↥S, j ≠ i → D.W (p i) j = 0)
    (v : ι → V K) (he : ∀ i ∈ S, D.C i (row (D.W i) v) =
      (A 0 (D.e i) 0).mulVec (D.C i (v i))) (i : ι) :
    v i = row (D.solve S p i) (fun j => v j) := by
  by_cases h : i ∈ S
  · let a : ↥S := ⟨i,h⟩
    let l := p a
    have hh := he l l.property
    have h0 : A (0:K) 0 0 = 0 := by
      ext s t; fin_cases s <;> fin_cases t <;> simp [A]
    rw [low l l.property,h0,zero_mulVec] at hh
    have hu := (D.C l).map_eq_zero_iff.mp hh
    rw [row,← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ S),
      sum_eq_single a] at hu
    · change D.W l i • v i + ∑ j : Rest S, D.W l j • v j = 0 at hu
      have hn : D.W l i ≠ 0 := hp a
      have heq := congrArg (fun x : V K => -(D.W l i)⁻¹ • x) (eq_neg_of_add_eq_zero_right hu)
      simp only [smul_sum, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ hn] at heq
      simp only [row,solve,h,↓reduceDIte,mul_smul,neg_smul]
      exact heq.symm
    · intro b _ hb
      rw [show D.W l b = 0 from hz a b hb,zero_smul]
    · simp
  · let a : Rest S := ⟨i,h⟩
    have he (j : Rest S) : D.solve S p i j = if j = a then 1 else 0 := by
      simp [solve,h,a,Subtype.ext_iff]
    simp [row,he,ite_smul,a]

theorem liftReduced (low : ∀ i ∈ S, D.e i = 0) (hp : ∀ i, D.W (p i) i ≠ 0)
    (hz : ∀ i j : ↥S, j ≠ i → D.W (p i) j = 0)
    (z : Rest S → K) (hg : (D.reduced S p).Good z) :
    D.Good (fun i => if h : i ∈ S then 0 else z ⟨i,h⟩) := by
  intro v hv
  have he := D.express S p low hp hz v (fun i hi => by simpa only [hi,↓reduceDIte] using hv i)
  let w : Rest S → V K := fun i => v i
  have hw : w = 0 := by
    apply hg
    intro i
    have hh : row (D.W i) v = row ((D.reduced S p).W i) w := by
      unfold row
      simp only [reduced,of_apply,sum_smul,mul_smul]
      rw [sum_comm (s := (univ : Finset (Rest S)))]
      exact sum_congr rfl fun j _ => by rw [he j,row,smul_sum]
    have hi := hv i
    simp only [hh,i.property,↓reduceDIte] at hi
    exact hi
  funext i
  rw [he i,show (fun j : Rest S => v j.val) = 0 from hw]
  simp [row]

end Net
end AlgebraicLifting.CharTwo.Directed
