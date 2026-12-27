import SerreConjectureIITrialityAndExceptional.SctCayley

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Oct

variable {K : Type} [Field K]
variable (a b c : K)
theorem addL (x y z : O K) :
    para a b c (x + y) z = para a b c x z + para a b c y z := by
  funext i
  fin_cases i <;> simp [para] <;> ring

theorem addR (x y z : O K) :
    para a b c x (y + z) = para a b c x y + para a b c x z := by
  funext i
  fin_cases i <;> simp [para] <;> ring

theorem smulL (d : K) (x y : O K) :
    para a b c (d • x) y = d • para a b c x y := by
  funext i
  fin_cases i <;> simp [para] <;> ring

theorem smulR (d : K) (x y : O K) :
    para a b c x (d • y) = d • para a b c x y := by
  funext i
  fin_cases i <;> simp [para] <;> ring

end SerreConjectureIITrialityAndExceptional.Oct
