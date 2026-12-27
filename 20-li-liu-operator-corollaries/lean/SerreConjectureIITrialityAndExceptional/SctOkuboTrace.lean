import SerreConjectureIITrialityAndExceptional.SctTraceless

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Okubo

variable {K : Type} [Field K]
variable (w : K)
theorem assoc (x y z : Space K) :
    polar (mul w x y) z = polar x (mul w y z) := by
  simp [polar, mul, raw, coords, mat, t]
  ring

theorem cyclic (x y z : Space K) :
    polar (mul w x y) z = polar (mul w z x) y := by
  simp [polar, mul, raw, coords, mat, t]
  ring

end SerreConjectureIITrialityAndExceptional.Okubo
