import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k]

/-- Evaluation at the infinitesimal parameter records the first jet. -/
theorem aeh_jet_constant (p : Polynomial k) :
    (Polynomial.aeval (DualNumber.eps : DualNumber k) p).fst = p.coeff 0 := by
  let π := TrivSqZeroExt.fstHom k k k
  have h : π.comp (Polynomial.aeval (DualNumber.eps : DualNumber k)) =
      Polynomial.aeval (0 : k) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X]
    rfl
  rw [Polynomial.coeff_zero_eq_aeval_zero, ← h]
  rfl

/-- At the cusp, the first jet in the squared variable has no polynomial lift. -/
theorem aeh_cusp_jet (y t : Polynomial k)
    (hy : Polynomial.aeval (DualNumber.eps : DualNumber k) y = DualNumber.eps)
    (ht : Polynomial.aeval (DualNumber.eps : DualNumber k) t = 0) :
    y ^ 2 + t ^ 3 ≠ 0 := by
  intro he
  have hty : Polynomial.X ∣ y := by
    rw [Polynomial.X_dvd_iff, ← aeh_jet_constant, hy]
    rfl
  have htt : Polynomial.X ∣ t := by
    rw [Polynomial.X_dvd_iff, ← aeh_jet_constant, ht]
    rfl
  obtain ⟨u, hu⟩ := hty
  obtain ⟨v, hv⟩ := htt
  rw [hu, hv, mul_pow, mul_pow, pow_succ Polynomial.X 2, mul_assoc,
    ← mul_add] at he
  have hh := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  have h0 : u.coeff 0 = 0 := by
    have hc := congrArg (Polynomial.aeval (0 : k)) hh
    rw [map_add, map_pow, map_mul, Polynomial.aeval_X, zero_mul, add_zero, map_zero] at hc
    rw [Polynomial.coeff_zero_eq_aeval_zero]
    exact eq_zero_of_pow_eq_zero hc
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
  rw [hu, hq, ← mul_assoc, ← sq, map_mul, map_pow, Polynomial.aeval_X,
    DualNumber.eps_pow_two, zero_mul] at hy
  exact zero_ne_one (congrArg TrivSqZeroExt.snd hy)

end ZariskiCancellationCharZeroDimThree
