module
public import LorentzianMatroidExpansion.MasonIndepGram
public import LorentzianMatroidExpansion.FactorialOperator
public import LorentzianMatroidExpansion.CapMultiplicity
public import LorentzianMatroidExpansion.MatroidBases

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [DecidableEq I] {p : Table I} {d : ℕ}

/-- In a rank-two link, a missing edge between active indices forces
every neighbor of the second index to be a neighbor of the first. -/
theorem MConvex.reroute (h : MConvex d p) {s : Multiset I} (hs : s.card + 2 = d)
    {i j k a : I} (hi : 0 < hess p s i a) (hj : 0 < hess p s j k)
    (hz : hess p s i j = 0) : 0 < hess p s i k := by
  by_cases ha : a = k
  · exact ha ▸ hi
  have hne : a ≠ j := by rintro rfl; exact (ne_of_gt hi) hz
  have he : (j ::ₘ k ::ₘ s).count a ≤ (i ::ₘ s).count a := by
    simp only [Multiset.count_cons_of_ne ha,Multiset.count_cons_of_ne hne]
    rw [Multiset.count_cons]
    omega
  rw [hsymmetric] at hi
  obtain ⟨b,hb,hm⟩ := h (i ::ₘ s) (j ::ₘ k ::ₘ s) a (by simp [hs]) (by simp [hs]) hi hj he
  change 0 < hess p s b i at hm
  rw [hsymmetric] at hm
  by_cases hbj : b = j
  · subst b; exact False.elim ((ne_of_gt hm) hz)
  by_cases hbk : b = k
  · exact hbk ▸ hm
  simp only [Multiset.count_cons_of_ne hbj,Multiset.count_cons_of_ne hbk] at hb
  rw [Multiset.count_cons] at hb
  omega

variable [Fintype I]

/-- A zero-one link is the all-ones matrix on its active set minus
the all-ones blocks belonging to the missing diagonal classes. -/
theorem MConvex.binary_link (h : MConvex d p) (s : Multiset I) (hs : s.card + 2 = d)
    (hb : ∀ i j, hess p s i j = 0 ∨ hess p s i j = 1) : OnePos (hess p s) := by
  classical
  let A := hess p s
  let live := fun i => ∃ k, 0 < A i k
  have sym : Symm A := hsymmetric p s
  have inclusion (i j k : I) (hi : live i) (hz : A i j = 0) : A j k ≤ A i k := by
    obtain ⟨a,ha⟩ := hi
    rcases hb j k with hj|hj
    · rcases hb i k with he|he <;> unfold A at * <;> simp [he,hj]
    have hp := h.reroute hs ha (show 0 < hess p s j k by rw [hj]; exact one_pos) hz
    rcases hb i k with he|he
    · rw [he] at hp; exact False.elim (lt_irrefl _ hp)
    · exact le_of_eq (hj.trans he.symm)
  let w : Vec I := fun i => if live i then 1 else 0
  let v : Vec I → Vec I := fun t i => if A i = t then
    (if live i ∧ A i i = 0 then 1 else 0) else 0
  apply one_gram_deficit sym w (univ.image A) v 0 0 le_rfl
  intro i j
  simp only [v,w,ite_mul,zero_mul,sum_ite_eq,mem_image_of_mem A (mem_univ i),
    ↓reduceIte,zero_mul,sub_zero]
  by_cases hi : live i
  · by_cases hj : live j
    · by_cases hz : A i j = 0
      · have eq : A j = A i := funext fun k =>
          (inclusion i j k hi hz).antisymm (inclusion j i k hj ((sym j i).trans hz))
        have hi0 : A i i = 0 := (congrFun eq i).symm.trans ((sym j i).trans hz)
        have hj0 : A j j = 0 := (congrFun eq j).trans hz
        simp [hi,hj,hz,eq,hi0,hj0]
      · have e : A i j = 1 := (hb i j).resolve_left hz
        by_cases he : A j = A i
        · have hn : A i i ≠ 0 := by rw [← congrFun he i, sym j i]; exact hz
          simp [hi,hj,hn,e]
        simp [hi,hj,he,e]
    have hz : A i j = 0 := (hb i j).resolve_right fun he =>
      hj ⟨i,by rw [sym j i,show A i j = 1 from he]; exact one_pos⟩
    simp [hi,hj,hz]
  have hz : A i j = 0 := (hb i j).resolve_right fun he =>
    hi ⟨j,by rw [show A i j = 1 from he]; exact one_pos⟩
  simp [hi,hz]

/-- Equivalence for the normalized generating series of a discrete
polymatroid. Repeated exponents are allowed. -/
theorem binary_iff_exchange (hb : ∀ s, p s = 0 ∨ p s = 1) :
    Lorentzian d p ↔ MConvex d p := by
  refine ⟨fun h => h.exch,fun h => ⟨?_,h,fun s hs => h.binary_link s hs (fun _ _ => hb _)⟩⟩
  intro s
  rcases hb s with e|e <;> simp [e]

theorem weighted_polymatroid (hb : ∀ s, p s = 0 ∨ p s = 1) (h : MConvex d p)
    {w : Vec I} (hw : ∀ i, 0 ≤ w i) :
    Lorentzian d (fun s => (s.map w).prod * p s) := by
  have hp := ((binary_iff_exchange hb).mpr h).specialize id w hw
  simpa only [show pull (fun i => w i • point (id i)) p =
    (fun s => (s.map w).prod * p s) from
    funext fun s => by rw [pull_coordinates,Multiset.map_id]] using hp

namespace Capacity

/-- Capacity at an arbitrary nonnegative integral exponent vector. -/
def capacityAt (p : Table I) (s : Multiset I) : ℝ :=
  sInf {r | ∃ x : Vec I, (∀ i, 0 < x i) ∧
    r = eval p s.card x / (∏ i, x i ^ s.count i)}

theorem multidegree_capacity (s : Multiset I) (hp : Lorentzian s.card p) :
    capacityAt p s * (Nat.factorial s.card : ℝ) / (s.card : ℝ)^s.card *
    (∏ i, (s.count i : ℝ)^s.count i / (Nat.factorial (s.count i) : ℝ)) ≤ coeff p s := by
  let S : Set ℝ := {r | ∃ x : Vec I, (∀ i, 0 < x i) ∧
    r = eval p s.card x / (∏ i, x i ^ s.count i)}
  have h : S.Nonempty := ⟨_,fun _ => 1,fun _ => one_pos,rfl⟩
  have hb : 0 ∈ lowerBounds S := by
    rintro _ ⟨x,hx,rfl⟩
    exact div_nonneg (div_nonneg (diag_nonneg hp.nn _ (fun i => (hx i).le))
      (Nat.cast_nonneg _)) (prod_pos fun i _ => pow_pos (hx i) _).le
  apply multidegree s hp.nn hp.good (le_csInf h hb)
  intro x hx
  apply (le_div_iff₀ (prod_pos fun i _ => pow_pos (hx i) _)).mp
  exact csInf_le (show BddBelow S from ⟨0,hb⟩) ⟨x,hx,rfl⟩

/-- Ordinary coefficient ratios along every two-coordinate slice, with
all other multiplicities held fixed. No division by a coefficient. -/
theorem exchange_ratio {s : Multiset I} (hp : Lorentzian (s.card + 2) p)
    {i j : I} (hne : i ≠ j) :
    ((s.count i : ℝ)+2) * ((s.count j : ℝ)+2) *
      coeff p (i ::ₘ i ::ₘ s) * coeff p (j ::ₘ j ::ₘ s) ≤
    ((s.count i : ℝ)+1) * ((s.count j : ℝ)+1) * coeff p (i ::ₘ j ::ₘ s)^2 := by
  have h := (hp.test s rfl).af (point i) (point j) (by rw [form_point]; exact hp.nn _)
  simp only [form_point,hess] at h
  have hc (t : Multiset I) : coeff p t = p t / multiFact t := rfl
  simp only [hc,mf_cons,Multiset.count_cons_self,Multiset.count_cons_of_ne hne,
    Nat.cast_add,Nat.cast_one,show (1 : ℝ)+1 = 2 by norm_num,add_assoc]
  have hf := mf_pos s
  field_simp
  exact h

end Capacity
end LorentzianMatroidExpansion
