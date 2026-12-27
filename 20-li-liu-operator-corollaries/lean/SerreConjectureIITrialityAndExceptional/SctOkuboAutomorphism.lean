import SerreConjectureIITrialityAndExceptional.SctOkuboRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Okubo

variable {K : Type} [Field K]
variable (w : K)

theorem automorphism (h : w ^ 2 + w + 1 = 0) (x y : Space K) :
    tau w (mul w x y) = mul w (tau w x) (tau w y) := by
  have h3 := cube w h
  have h4 : w ^ 4 = w := by linear_combination w * h3
  have h5 : w ^ 5 = w ^ 2 := by linear_combination w ^ 2 * h3
  funext i
  fin_cases i <;> simp [tau, mul, raw, coords, mat, t] <;> ring_nf <;> simp only [h3,h4,h5] <;> ring_nf <;> simp

end SerreConjectureIITrialityAndExceptional.Okubo
