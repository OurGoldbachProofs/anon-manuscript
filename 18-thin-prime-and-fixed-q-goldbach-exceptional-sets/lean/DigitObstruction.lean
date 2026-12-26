import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DigitObstruction
open Real

theorem entropy_tangent (x : ℝ) (hx : 0 < x) :
    log 100 + log x + 99 * log (100/99) ≤ 100 * log (1+x) := by
  have h₁ := log_le_sub_one_of_pos (show 0 < 100*x/(1+x) by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0 < (100/99)/(1+x) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hx.ne'] at h₁
  rw [log_div (by positivity) (by positivity)] at h₂
  have h₃ : 100*x/(1+x) + 99 * ((100/99)/(1+x)) = 100 := by
    field_simp
    ring
  linarith

theorem entropy_room : 3 * log 6 < log 100 + 99 * log (100/99) := by
  have h₁ := log_lt_log (by positivity) (show (109:ℝ)/100 < (100/99)^9 by norm_num)
  have h₂ := log_lt_log (by positivity) (show (6:ℝ)^3 < 100 * (109/100)^11 by norm_num)
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at h₂
  rw [log_pow] at h₁
  norm_num at h₁ h₂
  linarith

theorem slope_room : (87:ℝ)/100 * log 7 < log 6 := by
  have h := log_lt_log (by positivity) (show (7:ℝ)^7 < 6^8 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith [log_pos (show (1:ℝ) < 7 by norm_num)]

theorem no_gain (p : ℝ) (hp : p ≤ 4) :
    (4-p) * (87/10000) * log 7 < log (1+(6:ℝ)^(1-p)) := by
  have h := entropy_tangent ((6:ℝ)^(1-p)) (by positivity)
  rw [log_rpow (by norm_num : (0:ℝ) < 6)] at h
  have h' := mul_le_mul_of_nonneg_left slope_room.le (sub_nonneg.mpr hp)
  linarith [entropy_room]

end DigitObstruction

#print axioms DigitObstruction.entropy_tangent
#print axioms DigitObstruction.entropy_room
#print axioms DigitObstruction.slope_room
#print axioms DigitObstruction.no_gain
