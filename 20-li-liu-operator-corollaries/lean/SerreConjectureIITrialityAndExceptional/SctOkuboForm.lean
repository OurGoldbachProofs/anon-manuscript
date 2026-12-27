import SerreConjectureIITrialityAndExceptional.SctTraceless

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Okubo

variable {K : Type} [Field K]
variable (w : K)
theorem expand [NeZero (2 : K)] [NeZero (3 : K)] (x y : Space K) :
    norm (x + y) = norm x + norm y + polar x y := by
  have hs : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by ring]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  simp [norm, polar, t]
  field_simp
  ring

theorem quad (d : K) (x : Space K) :
    norm (d • x) = d ^ 2 * norm x := by
  simp [norm, t]
  ring

theorem scale (d : K) (x y : Space K) :
    polar (d • x) y = d * polar x y := by
  simp [polar, t]
  ring

theorem linear (x y z : Space K) :
    polar (x + y) z = polar x z + polar y z := by
  simp [polar, t]
  ring

theorem diagonal [NeZero (2 : K)] [NeZero (3 : K)] (x : Space K) :
    polar x x = 2 * norm x := by
  have hs : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by ring]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  simp [norm, polar, t]
  field_simp
  ring

end SerreConjectureIITrialityAndExceptional.Okubo
