import SerreConjectureIITrialityAndExceptional.SctCayley

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Oct

variable {K : Type} [Field K]
variable (a b c : K)
theorem assoc (x y z : O K) :
    polar a b c (para a b c x y) z = polar a b c x (para a b c y z) := by
  simp [para, polar]
  ring

theorem cyclic (x y z : O K) :
    polar a b c (para a b c x y) z = polar a b c (para a b c z x) y := by
  simp [para, polar]
  ring

end SerreConjectureIITrialityAndExceptional.Oct
