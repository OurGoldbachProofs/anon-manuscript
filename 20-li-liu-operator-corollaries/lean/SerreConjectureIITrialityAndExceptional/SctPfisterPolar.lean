import SerreConjectureIITrialityAndExceptional.SctCayley

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Oct

variable {K : Type} [Field K]
variable (a b c : K)
theorem expand (x y : O K) :
    norm a b c (x + y) = norm a b c x + norm a b c y + polar a b c x y := by
  simp [norm, polar]
  ring

theorem quad (d : K) (x : O K) :
    norm a b c (d • x) = d ^ 2 * norm a b c x := by
  simp [norm]
  ring

theorem scale (d : K) (x y : O K) :
    polar a b c (d • x) y = d * polar a b c x y := by
  simp [polar]
  ring

theorem linear (x y z : O K) :
    polar a b c (x + y) z = polar a b c x z + polar a b c y z := by
  simp [polar]
  ring

theorem diagonal (x : O K) :
    polar a b c x x = 2 * norm a b c x := by
  simp [norm, polar]
  ring

end SerreConjectureIITrialityAndExceptional.Oct
