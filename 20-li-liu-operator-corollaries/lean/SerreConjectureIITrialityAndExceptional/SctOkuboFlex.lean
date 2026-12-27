import SerreConjectureIITrialityAndExceptional.SctTraceless

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Okubo

variable {K : Type} [Field K]
variable (w : K)

def bracket (x y : Space K) : Space K :=
  coords (mat y * mat x - mat x * mat y)

theorem raw_left (h : w ^ 2 + w + 1 = 0) (x y : Space K) (i : Fin 8) :
    2 * raw w (raw w x y) x i = 3 * t x x * y i := by
  suffices 2 * raw w (raw w x y) x i - 3 * t x x * y i =
      (2 * bracket (bracket x y) x i) * (w ^ 2 + w + 1) by
    rw [h, mul_zero] at this
    exact sub_eq_zero.mp this
  fin_cases i <;> simp [bracket, raw, coords, mat, t] <;> ring

theorem opposite (x y : Space K) : mul (-1 - w) y x = mul w x y := by
  have h : t y x = t x y := by unfold t; ring
  unfold mul raw
  rw [h, show 1 - (-1 - w) = 2 + w by ring, show 2 + (-1 - w) = 1 - w by ring, add_comm]

end SerreConjectureIITrialityAndExceptional.Okubo
