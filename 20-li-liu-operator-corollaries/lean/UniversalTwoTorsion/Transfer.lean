import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace UniversalTwoTorsion

/-- The common determinant is essential when the different representations
are recombined. This version also works before localizing at the determinant. -/
theorem traceTransfer {R : Type*} [CommRing R] (X Y : Matrix (Fin 2) (Fin 2) R) :
    X.trace * Y.trace = (X * Y).trace + (X * Y.adjugate).trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.adjugate_fin_two, Fin.sum_univ_two, Matrix.mul_apply]
  ring

theorem traceTransferUnit {R : Type*} [Field R] (X Y : Matrix (Fin 2) (Fin 2) R)
    (h : Y.det ≠ 0) :
    X.trace * Y.trace = (X * Y).trace + Y.det * (X * Y⁻¹).trace := by
  rw [traceTransfer, Matrix.inv_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Ring.inverse_eq_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- Schur bound for a link between consecutive chaos levels. -/
theorem shiftBound (u v x c : ℝ) (hx : 0 < x) (hc : 0 < c) :
    2*u*v ≤ c/x * u^2 + x/c * v^2 := by
  field_simp
  nlinarith only [sq_nonneg (c*u-x*v)]

theorem supportFloor (c s : ℝ) (hc : 0 < c) (he : c^2+4*c=2) :
    2*(1-s)+s/c+c*(1-s)/2 = 2+c/2 := by
  field_simp
  linear_combination -s * he

#print axioms traceTransfer
#print axioms traceTransferUnit
#print axioms shiftBound
#print axioms supportFloor
end UniversalTwoTorsion
