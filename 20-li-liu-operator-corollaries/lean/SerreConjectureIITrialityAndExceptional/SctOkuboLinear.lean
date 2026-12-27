import SerreConjectureIITrialityAndExceptional.SctTraceless

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Okubo

variable {K : Type} [Field K]
variable (w : K)
theorem addL (x y z : Space K) :
    mul w (x + y) z = mul w x z + mul w y z := by
  funext i
  fin_cases i <;> simp [mul, raw, coords, mat, t] <;> ring

theorem addR (x y z : Space K) :
    mul w x (y + z) = mul w x y + mul w x z := by
  funext i
  fin_cases i <;> simp [mul, raw, coords, mat, t] <;> ring

theorem smulL (d : K) (x y : Space K) :
    mul w (d • x) y = d • mul w x y := by
  funext i
  fin_cases i <;> simp [mul, raw, coords, mat, t] <;> ring

theorem smulR (d : K) (x y : Space K) :
    mul w x (d • y) = d • mul w x y := by
  funext i
  fin_cases i <;> simp [mul, raw, coords, mat, t] <;> ring

end SerreConjectureIITrialityAndExceptional.Okubo
