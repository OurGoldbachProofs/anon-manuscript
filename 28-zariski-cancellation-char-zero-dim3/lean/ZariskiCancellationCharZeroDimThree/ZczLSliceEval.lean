import ZariskiCancellationCharZeroDimThree.ZczLBase
import Mathlib.Algebra.Polynomial.Derivative

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable {D : Derivation k A A} {s : A}

/-- The derivative on a polynomial in a slice with invariant coefficients. -/
theorem slice_chain (hs : D s = 1) (p : Polynomial (lndKer D)) :
    D (Polynomial.aeval s p) = Polynomial.aeval s p.derivative := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.derivative_C, map_zero]
    exact a.property
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, D.leibniz, hs, ih,
      Polynomial.derivative_mul (g := Polynomial.X), Polynomial.derivative_X, mul_one,
      map_add, map_mul _ _ Polynomial.X, Polynomial.aeval_X, smul_eq_mul, smul_eq_mul,
      mul_one, mul_comm s, add_comm]

theorem slice_iterate_chain (hs : D s = 1) (p : Polynomial (lndKer D)) (n : ℕ) :
    (D^[n]) (Polynomial.aeval s p) =
      Polynomial.aeval s (Polynomial.derivative^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', slice_chain hs]

theorem slice_polynomial_killed (hs : D s = 1) (p : Polynomial (lndKer D)) :
    (D^[p.natDegree + 1]) (Polynomial.aeval s p) = 0 := by
  rw [slice_iterate_chain hs, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _),
    map_zero]

theorem slice_lnd_of_surjective (hs : D s = 1)
    (h : Function.Surjective (Polynomial.aeval (R := lndKer D) s)) : IsLND D := by
  intro a
  obtain ⟨p, rfl⟩ := h a
  exact ⟨_, slice_polynomial_killed hs p⟩

end ZariskiCancellationCharZeroDimThree
