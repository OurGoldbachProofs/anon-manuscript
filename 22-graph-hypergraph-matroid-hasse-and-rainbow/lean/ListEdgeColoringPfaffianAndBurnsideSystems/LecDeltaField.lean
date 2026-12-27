import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Delta

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype K]

/-- Splitting a monomial sum into one-dimensional power sums. -/
theorem sum_monomial (d : I →₀ ℕ) (a : K) :
    (∑ x : I → K, MvPolynomial.eval x (MvPolynomial.monomial d a)) =
      a * ∏ i : I, ∑ y : K, y ^ d i := by
  rw [Fintype.prod_sum (fun (i : I) (y : K) => y ^ d i), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem sum_monomial_small (d : I →₀ ℕ) (a : K)
    (h : d.degree < Fintype.card I * (Fintype.card K - 1)) :
    (∑ x : I → K, MvPolynomial.eval x (MvPolynomial.monomial d a)) = 0 := by
  have hex : ∃ i, d i < Fintype.card K - 1 := by
    by_contra! hh
    apply h.not_ge
    rw [Finsupp.degree_eq_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  obtain ⟨i, hi⟩ := hex
  rw [sum_monomial, Finset.prod_eq_zero (Finset.mem_univ i)
    (FiniteField.sum_pow_lt_card_sub_one K _ hi), mul_zero]

/-- A polynomial below the full-grid threshold sums to zero, including when a
variable is absent. Its missing exponent is then zero, whose power sum is zero. -/
theorem sum_small {Q : MvPolynomial I K}
    (h : Q.totalDegree < Fintype.card I * (Fintype.card K - 1)) :
    (∑ x : I → K, MvPolynomial.eval x Q) = 0 := by
  conv_lhs => rw [MvPolynomial.as_sum Q]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun d hd => sum_monomial_small d _ ?_)
  exact lt_of_le_of_lt (MvPolynomial.le_totalDegree hd) h

omit [Fintype I] [DecidableEq I] [Fintype K] in
theorem bound_product {A : Type} (s : Finset A) (L : A → MvPolynomial I K)
    (h : ∀ a ∈ s, (L a).totalDegree ≤ 1) :
    (∏ a ∈ s, L a).totalDegree ≤ s.card := by
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum h

end Lec.Delta
