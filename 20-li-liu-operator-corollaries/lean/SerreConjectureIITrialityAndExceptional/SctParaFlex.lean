import SerreConjectureIITrialityAndExceptional.SctCayley

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Oct

variable {K : Type} [Field K]
variable (a b c : K)
theorem left (x y : O K) :
    para a b c (para a b c x y) x = norm a b c x • y := by
  funext i
  fin_cases i <;> simp [para, norm] <;> ring

theorem right (x y : O K) :
    para a b c x (para a b c y x) = norm a b c x • y := by
  funext i
  fin_cases i <;> simp [para, norm] <;> ring

end SerreConjectureIITrialityAndExceptional.Oct
