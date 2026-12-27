import SerreUniformitySiegelAndNonSplitCartan.SusUMatrices

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
open scoped commutatorElement
variable {R : Type*} [CommRing R]

/-- Commutating opposite roots allows direct control of the bottom right entry. -/
theorem pivotCommVal (r z : R) :
    (⁅upperStep r, lowerStep (r * (-z))⁆).val =
      !![1-r^2*z+r^4*z^2,r^3*z;r^3*z^2,1+r^2*z] := by
  rw [commutatorElement_def, upperInv, lowerInv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, upperStepVal, lowerStepVal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pivotDet (r z a b : R) :
    GeneralLinearGroup.det (upperStep a * ⁅upperStep r, lowerStep (r * (-z))⁆ * lowerStep b) = 1 := by
  have hU : GeneralLinearGroup.det (upperStep a) = 1 := by
    apply Units.ext
    change (upperStep a).val.det = 1
    simp [upperStepVal]
  have hL : GeneralLinearGroup.det (lowerStep b) = 1 := by
    apply Units.ext
    change (lowerStep b).val.det = 1
    simp [lowerStepVal]
  rw [map_mul, map_mul, hU, hL, one_mul, mul_one, map_commutatorElement,
    commutatorElement_def, mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]

theorem unitPivotUnique {A B : GL (Fin 2) R}
    (ha : GeneralLinearGroup.det A = 1) (hb : GeneralLinearGroup.det B = 1)
    (hu : IsUnit (A.val 1 1)) (h01 : A.val 0 1 = B.val 0 1)
    (h10 : A.val 1 0 = B.val 1 0) (h11 : A.val 1 1 = B.val 1 1) : A = B := by
  have h : A.val.det = B.val.det := congrArg Units.val (ha.trans hb.symm)
  rw [Matrix.det_fin_two, Matrix.det_fin_two, ← h01, ← h10, ← h11] at h
  have h00 : A.val 0 0 = B.val 0 0 := hu.mul_right_cancel (sub_left_inj.mp h)
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11

theorem pivotFactor {g : GL (Fin 2) R} (hg : GeneralLinearGroup.det g = 1)
    (r x y z : R) (h01 : g.val 0 1 = r ^ 2 * x) (h10 : g.val 1 0 = r ^ 2 * y)
    (h11 : g.val 1 1 = 1 + r ^ 2 * z) (hu : IsUnit (1 + r ^ 2 * z)) :
    ∃ a b : R, g = upperStep (r ^ 2 * a) * ⁅upperStep r, lowerStep (r * (-z))⁆ *
      lowerStep (r ^ 2 * b) := by
  obtain ⟨w, hw⟩ := IsUnit.exists_left_inv hu
  refine ⟨(x - r*z)*w, (y-r*z^2)*w, unitPivotUnique hg (pivotDet ..) (h11.symm ▸ hu) ?_ ?_ ?_⟩
  · simp only [Units.val_mul, pivotCommVal]
    simp [h01, upperStepVal, lowerStepVal,
      Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -r^2*(x-r*z)*hw
  · simp only [Units.val_mul, pivotCommVal]
    simp [h10, upperStepVal, lowerStepVal,
      Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -r^2*(y-r*z^2)*hw
  · simp only [Units.val_mul, pivotCommVal]
    simp [h11, upperStepVal, lowerStepVal,
      Matrix.mul_apply, Fin.sum_univ_two]

end SerreUniformitySiegelAndNonSplitCartan
