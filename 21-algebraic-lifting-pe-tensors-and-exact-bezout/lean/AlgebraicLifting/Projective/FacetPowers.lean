import AlgebraicLifting.Projective.FacetInfinity

/-! # Computing homogeneous completions of sparse rows -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

namespace Facet
open Intersection Finset
open scoped Pointwise

variable {ι K : Type} [Field K] [Fintype ι]

theorem complete_sum_of_subset (d : ℕ) (p : MvPolynomial ι K)
    {s : Finset (ι →₀ ℕ)} (h : p.support ⊆ s) :
    complete d p = ∑ e ∈ s, monomial (completeExponent d e) (p.coeff e) := by
  apply sum_subset h
  intro e _ he
  rw [notMem_support_iff.mp he,monomial_zero]

theorem complete_sub (d : ℕ) (p q : MvPolynomial ι K) :
    complete d (p - q) = complete d p - complete d q := by
  classical
  rw [complete_sum_of_subset _ _ (support_sub ι p q),
    complete_sum_of_subset _ p (subset_union_left (s₂ := q.support)),
    complete_sum_of_subset _ q (subset_union_right (s₁ := p.support)), ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  rw [coeff_sub, map_sub]

theorem complete_X_pow (d n : ℕ) (i : ι) :
    complete d ((X i : MvPolynomial ι K) ^ n) =
      X (Sum.inl ()) ^ (d - n) * X (Sum.inr i) ^ n := by
  classical
  rw [X_pow_eq_monomial, complete, support_monomial, ite_eq_right one_ne_zero, sum_singleton,
    coeff_monomial, ite_eq_left rfl, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul]
  congr 2
  ext j
  cases j with
  | inl u => cases u; simp [exponent_left, Finsupp.single_apply]
  | inr k => simp [exponent_right, Finsupp.single_apply]

theorem complete_X (d : ℕ) (i : ι) :
    complete d (X i : MvPolynomial ι K) =
      X (Sum.inl ()) ^ (d - 1) * X (Sum.inr i) := by
  simpa using complete_X_pow (K := K) d 1 i

theorem complete_one (d : ℕ) (i : ι) :
    complete d (1 : MvPolynomial ι K) = X (Sum.inl ()) ^ d := by
  simpa using complete_X_pow (K := K) d 0 i

def simplexPoly (ι : Type) [Fintype ι] (d : ℕ) : MixedVolume.Poly ι :=
  ⟨(blockPoly_hull (label ι) (fun _ => d)).choose,
    ⟨0,(blockPoly_hull (label ι) (fun _ => d)).choose_spec.1⟩⟩

variable [DecidableEq ι]

theorem simplex_body (d : ℕ) : (simplexPoly ι d).body = (d : ℝ) • unitSimplex ι := by
  rw [simplex_dilate]
  exact (blockPoly_hull (label ι) (fun _ => d)).choose_spec.2.symm

theorem power_mem {d n : ℕ} (h : n ≤ d) (i : ι) :
    X i ^ n ∈ MixedVolume.slice K (simplexPoly ι d).body := by
  rw [X_pow_eq_monomial]
  apply (monomial_mem_restrictSupport K).mpr
  left
  apply (simplex_membership (simplex_body d) _).mpr
  simpa [Finsupp.single_apply] using h

end Facet

end AlgebraicLifting.Projective
