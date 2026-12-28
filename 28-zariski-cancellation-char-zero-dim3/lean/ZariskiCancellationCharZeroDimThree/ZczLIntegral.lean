import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable (k R : Type*) [Field k] [CharZero k] [CommRing R] [Algebra k R]
include k

/-- Every nonzero natural number acts by a unit, even on a possibly
nonreduced algebra over a field of characteristic zero. -/
theorem lnd_nat_unit (n : ℕ) (h : n ≠ 0) : IsUnit (n : R) := by
  have hu := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr h : (n : k) ≠ 0)).map
    (algebraMap k R)
  rwa [map_natCast] at hu

theorem lnd_polynomial_constant {p : Polynomial R} (h : p.derivative = 0) :
    p = Polynomial.C (p.coeff 0) := by
  ext n
  cases n with
  | zero => rw [Polynomial.coeff_C_zero]
  | succ n =>
    rw [Polynomial.coeff_C_succ]
    apply (lnd_nat_unit k R _ (Nat.succ_ne_zero n)).mul_left_eq_zero.mp
    rw [Nat.cast_succ, ← Polynomial.coeff_derivative, h, Polynomial.coeff_zero]

/-- Integration of a polynomial over an algebra containing the rationals.
No field or domain hypothesis on the coefficient algebra is needed. -/
theorem lnd_polynomial_primitive (p : Polynomial R) :
    ∃ q : Polynomial R, q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, Polynomial.derivative_add⟩
  | monomial n a =>
    obtain ⟨b, hb⟩ := (lnd_nat_unit k R _ (Nat.succ_ne_zero n)).exists_left_inv
    refine ⟨Polynomial.monomial (n + 1) (a * b), ?_⟩
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, mul_assoc, hb, mul_one]

end ZariskiCancellationCharZeroDimThree
