import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
open scoped commutatorElement
variable {R : Type*} [CommRing R]

noncomputable def upperStep (t : R) : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![1,t;0,1] (by simp)

noncomputable def lowerStep (t : R) : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![1,0;t,1] (by simp)

noncomputable def scaleFirst (u : R) (hu : IsUnit u) : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![u,0;0,1] (by simpa using hu)

noncomputable def scaleLast (u : R) (hu : IsUnit u) : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![1,0;0,u] (by simpa using hu)

theorem upperStepVal (t : R) : (upperStep t).val = !![1,t;0,1] := rfl

theorem lowerStepVal (t : R) : (lowerStep t).val = !![1,0;t,1] := rfl

theorem scaleFirstVal (u : R) (hu : IsUnit u) : (scaleFirst u hu).val = !![u,0;0,1] := rfl

theorem scaleLastVal (u : R) (hu : IsUnit u) : (scaleLast u hu).val = !![1,0;0,u] := rfl

theorem upperInv (t : R) : (upperStep t)⁻¹ = upperStep (-t) := by
  apply inv_eq_of_mul_eq_one_right
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, upperStepVal, Matrix.mul_apply, Fin.sum_univ_two]

theorem lowerInv (t : R) : (lowerStep t)⁻¹ = lowerStep (-t) := by
  apply inv_eq_of_mul_eq_one_right
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, lowerStepVal, Matrix.mul_apply, Fin.sum_univ_two]

theorem commutatorFromSquare {G : Type*} [Group G] {a b c : G}
    (e : a * b = c * b * a) : ⁅a,b⁆ = c := by
  rw [commutatorElement_def, e, mul_inv_cancel_right, mul_inv_cancel_right]

theorem upperStepComm (r x : R) (hu : IsUnit (1 + r)) :
    ⁅scaleFirst (1 + r) hu, upperStep (r * x)⁆ = upperStep (r ^ 2 * x) := by
  apply commutatorFromSquare
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, upperStepVal, scaleFirstVal, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem lowerStepComm (r x : R) (hu : IsUnit (1 + r)) :
    ⁅scaleLast (1 + r) hu, lowerStep (r * x)⁆ = lowerStep (r ^ 2 * x) := by
  apply commutatorFromSquare
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, lowerStepVal, scaleLastVal, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end SerreUniformitySiegelAndNonSplitCartan
