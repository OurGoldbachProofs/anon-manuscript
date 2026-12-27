import SerreUniformitySiegelAndNonSplitCartan.SusUMatrices

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
variable {R : Type*} [CommRing R]
variable {S : Type*} [CommRing S] (f : R →+* S) {r : R}

theorem upperStepReduces (h : f r = 0) (x : R) :
    GeneralLinearGroup.map f (upperStep (r*x)) = 1 := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, upperStepVal, h]

theorem lowerStepReduces (h : f r = 0) (x : R) :
    GeneralLinearGroup.map f (lowerStep (r*x)) = 1 := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, lowerStepVal, h]

theorem scaleFirstReduces (h : f r = 0) (hu : IsUnit (1 + r)) :
    GeneralLinearGroup.map f (scaleFirst (1 + r) hu) = 1 := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, scaleFirstVal, h]

theorem scaleLastReduces (h : f r = 0) (hu : IsUnit (1 + r)) :
    GeneralLinearGroup.map f (scaleLast (1 + r) hu) = 1 := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, scaleLastVal, h]

end SerreUniformitySiegelAndNonSplitCartan
