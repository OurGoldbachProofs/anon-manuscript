import AlgebraicLifting.CharTwo.Net

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Directed
open Matrix Finset AlgebraicLifting.CharTwo.Frequency
open scoped Classical
variable {ι K : Type} [Field K]
open AlgebraicLifting.CharTwo.Graph (A pair quadric graphQuadric graphDisjoint)

namespace Net
variable (D : Net ι K)

def restrict (S : Finset ι) : Net ↥S K where
  W := D.W.submatrix Subtype.val Subtype.val
  e i := D.e i
  C i := D.C i
  symp i := D.symp i
  flag i := D.flag i

theorem subDAG (ha : Model.DAG D.W D.e) (S : Finset ι) :
    Model.DAG (D.restrict S).W (D.restrict S).e := by
  classical
  intro B hB hne
  obtain ⟨j,hj,h⟩ := ha (B.image Subtype.val) (by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    exact hB l hl) (hne.image _)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  exact ⟨a,ha,fun l hl => h l (mem_image_of_mem _ hl)⟩

variable [Fintype ι]

def support (v : ι → V K) := univ.filter fun i => v i ≠ 0
def vals (z : ι → Kˣ) (i : ι) : K := z i

theorem solScale (z : ι → K) (v : ι → V K) (h : D.sol z v) (c : K) :
    D.sol z (c • v) := by
  intro i
  have he : row (D.W i) (c • v) = c • row (D.W i) v := by
    simp only [row,Pi.smul_apply,smul_sum,smul_comm (D.W i _) c]
  rw [he,map_smul,h i,Pi.smul_apply,map_smul,mulVec_smul]

theorem solRestrict (S : Finset ι) (z : ι → K) (v : ι → V K)
    (h : D.sol z v) (hs : support v = S) :
    (D.restrict S).sol (fun i => z i) (fun i => v i) := by
  intro i
  have hu : row ((D.restrict S).W i) (fun j => v j) = row (D.W i) v := by
    change ∑ j : ↥S, D.W i j • v j = _
    have hs' : ∑ j ∈ S, D.W i j • v j = row (D.W i) v := by
      apply sum_subset (subset_univ S)
      intro j _ hj
      rw [← hs] at hj
      have hv : v j = 0 := by simpa [support] using hj
      rw [hv,smul_zero]
    exact (Finset.sum_attach S (fun j => D.W i j • v j)).trans hs'
  rw [hu]
  exact h i

variable [CharP K 2]
theorem recover (z w : ι → Kˣ) (v : ι → V K) (hz : D.sol (vals z) v)
    (hw : D.sol (vals w) v) (i : ι) (hi : i ∈ support v) : z i = w i := by
  by_contra hn
  have he := graphDisjoint (s := 0) (e := D.e i)
    (show vals z i ≠ vals w i from mt Units.ext hn) ((hz i).symm.trans (hw i))
  exact (mem_filter.mp hi).2 ((D.C i).map_eq_zero_iff.mp he)

variable [Fintype K] [DecidableEq ι]

theorem supportBound (ha : Model.DAG D.W D.e)
    (w : (ι → Kˣ) → ι → V K) (hsol : ∀ z, D.sol (vals z) (w z)) (hne : ∀ z, w z ≠ 0)
    (S : Finset ι) :
    Fintype.card {p : (ι → Kˣ) × Kˣ // support (w p.1) = S} ≤
      Model.scale S.card * Fintype.card K ^ Fintype.card ι := by
  let X := {p : (ι → Kˣ) × Kˣ // support (w p.1) = S}
  let U := D.restrict S
  let vec := fun p : X => (p.val.2 : K) • w p.val.1
  have hv (p : X) : support (vec p) = S := by
    rw [← p.property]
    ext i
    simp [support,vec]
  have hs (p : X) := D.solScale _ _ (hsol p.val.1) (p.val.2 : K)
  let Y := {x // U.model.allowed x}
  let get : X → Y := fun p => ⟨split (fun i : ↥S => vec p i),
    U.valid (D.solRestrict S _ _ (hs p) (hv p))
      (fun i => (mem_filter.mp (show i.val ∈ support (vec p) by rw [hv]; exact i.property)).2)
      (fun i => Units.ne_zero _)⟩
  let F : X → Y × (↥(Sᶜ : Finset ι) → K) := fun p => (get p, fun i => vals p.val.1 i)
  have hi : Function.Injective F := by
    intro a b he
    have hev : vec a = vec b := by
      funext i
      by_cases h : i ∈ S
      · have hh := congrArg (fun p => (p.1 : Y).val) he
        ext j
        fin_cases j
        · exact congrFun (congrArg Prod.fst hh) (⟨i,h⟩ : ↥S)
        · exact congrFun (congrArg Prod.snd hh) (⟨i,h⟩ : ↥S)
      · have h0 (p : X) : vec p i = 0 := by
          have : i ∉ support (vec p) := by rwa [hv]
          simpa [support] using this
        rw [h0,h0]
    have hez : a.val.1 = b.val.1 := by
      funext i
      by_cases h : i ∈ S
      · apply D.recover _ _ (vec a) (hs a) (by rw [hev]; exact hs b) i
        rwa [hv]
      exact Units.ext (congrFun (congrArg Prod.snd he) (⟨i,mem_compl.mpr h⟩ : ↥(Sᶜ : Finset ι)))
    apply Subtype.ext
    refine Prod.ext hez (Units.ext ?_)
    unfold vec at hev
    rw [hez] at hev
    exact smul_left_injective K (hne b.val.1) hev
  refine (Fintype.card_le_of_injective F hi).trans ?_
  have h := U.model.count (D.subDAG ha S)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_compl]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le S.card_le_univ]

end Net
end AlgebraicLifting.CharTwo.Directed
