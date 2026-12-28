module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.CharP.Two

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

namespace Matching
noncomputable section

variable {ι R : Type} [LinearOrder ι] [Fintype ι] [CommRing R] [CharP R 2]

def weight (A : Matrix ι ι R) (s : Equiv.Perm ι) : R := ∏ i, A (s i) i

def pairs (A : Matrix ι ι R) (s : Equiv.Perm ι) : R :=
  ∏ i : ι with i < s i, A (s i) i

def perfect (s : Equiv.Perm ι) := s⁻¹ = s ∧ ∀ i, s i ≠ i

/-- In characteristic two the signs of the matchings are trivial. -/
def pf (A : Matrix ι ι R) : R := by
  classical
  exact ∑ s : Equiv.Perm ι with perfect s, pairs A s

omit [LinearOrder ι] [CharP R 2] in
lemma reverse_weight (A : Matrix ι ι R) (h : A.IsSymm) (s : Equiv.Perm ι) :
    weight A s⁻¹ = weight A s := by
  symm
  unfold weight
  refine (show (∏ i, A (s i) i) = ∏ i, A (s⁻¹ (s i)) (s i) from ?_).trans
    (Equiv.prod_comp s (fun i => A (s⁻¹ i) i))
  exact Finset.prod_congr rfl fun i _ => by rw [show s⁻¹ (s i) = i from s.symm_apply_apply _]; exact h.apply i (s i)

omit [CharP R 2] in
lemma match_sq (A : Matrix ι ι R) (h : A.IsSymm) (s : Equiv.Perm ι) (hs : perfect s) :
    weight A s = pairs A s ^ 2 := by
  have inv (i : ι) : s (s i) = i := by
    have e : s⁻¹ (s i) = i := s.symm_apply_apply _
    rw [hs.1] at e
    exact e
  have e : pairs A s = ∏ i : ι with ¬ i < s i, A (s i) i := by
    unfold pairs
    apply Finset.prod_bij' (fun i _ => s i) (fun i _ => s i)
    · intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,inv] at *
      exact hi.not_gt
    · intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,inv] at *
      exact (le_of_not_gt hi).lt_of_ne (hs.2 i)
    · exact fun i _ => inv i
    · exact fun i _ => inv i
    · intro i _
      rw [inv]
      exact h.apply i (s i)
  rw [sq]
  rw [show pairs A s * pairs A s = pairs A s * (∏ i : ι with ¬ i < s i, A (s i) i)
    from congrArg (pairs A s * ·) e]
  exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i < s i) (fun i => A (s i) i)).symm

lemma sum_squares {α : Type} (S : Finset α) (f : α → R) :
    (∑ i ∈ S, f i)^2 = ∑ i ∈ S, (f i)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha, add_sq, ih, show (2:R) = 0 from by
      simpa using (CharP.cast_eq_zero R 2),zero_mul,zero_mul,add_zero]

theorem pf_sq (A : Matrix ι ι R) (h : A.IsSymm) (d : ∀ i, A i i = 0) :
    pf A ^ 2 = A.det := by
  classical
  have det : A.det = ∑ s : Equiv.Perm ι, weight A s := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs|hs <;>
      simp [hs,weight,CharTwo.neg_eq]
  have cancel : ∑ s : Equiv.Perm ι with ¬ perfect s, weight A s = 0 := by
    refine Finset.sum_involution (fun s _ => s⁻¹) ?_ ?_ ?_ ?_
    · intro s _
      rw [reverse_weight A h,CharTwo.add_self_eq_zero]
    · intro s hs hn eq
      apply (Finset.mem_filter.mp hs).2
      refine ⟨eq,fun i hi => hn ?_⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,d])
    · intro s hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he => (Finset.mem_filter.mp hs).2 ?_⟩
      have e := he.1
      rw [inv_inv] at e
      rwa [e]
    · exact fun _ _ => inv_inv _
  rw [det,← Finset.sum_filter_add_sum_filter_not Finset.univ perfect, cancel,add_zero,pf,sum_squares]
  exact Finset.sum_congr rfl fun s hs => (match_sq A h s (Finset.mem_filter.mp hs).2).symm

theorem nonsingular {K : Type} [Field K] [CharP K 2] (A : Matrix ι ι K)
    (h : A.IsSymm) (d : ∀ i, A i i = 0) :
    pf A ≠ 0 ↔ Function.Injective A.mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    ← pf_sq A h d]
  simp

end
end Matching

end Qdf
