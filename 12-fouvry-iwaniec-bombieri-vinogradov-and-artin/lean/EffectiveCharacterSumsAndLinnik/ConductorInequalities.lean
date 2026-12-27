import EffectiveCharacterSumsAndLinnik.LinnikCharacterInterfaces
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

theorem log_cutoff {p : ℕ} (hp : 3000 ≤ p) : 8 ≤ Real.log p := by
  have t := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 8
  rw [← Real.exp_nat_mul] at t
  norm_num at t
  have h : (3000 : ℝ) ≤ p := by exact_mod_cast hp
  exact (Real.le_log_iff_exp_le (by linarith : 0 < (p : ℝ))).mpr (by linarith)

theorem log_sq_below {p : ℝ} (h : 1 < p) : (Real.log p)^2 < p := by
  have u := Real.log_pos h
  have a := Real.add_one_le_exp (Real.log p/2 - 1)
  have b := mul_lt_mul_of_pos_left Real.exp_one_gt_two (Real.exp_pos (Real.log p/2-1))
  rw [← Real.exp_add, sub_add_cancel] at b
  have v := pow_lt_pow_left₀ (show Real.log p < Real.exp (Real.log p/2) by linarith)
    u.le (by decide : (2:ℕ) ≠ 0)
  rwa [sq (Real.exp _), ← Real.exp_add, add_halves, Real.exp_log (by linarith)] at v

theorem double_log_floor {s : ℝ} (hs : 8 ≤ s) :
    2*(s-8) ≤ s * (Real.log (s^2) - 4) := by
  have h0 : 0 < s := by linarith
  have u := Real.log_le_sub_one_of_pos (show 0 < 8/s by positivity)
  rw [Real.log_div (by norm_num) h0.ne', show (8:ℝ) = 2^3 by norm_num,
    Real.log_pow] at u
  norm_num at u
  rw [Real.log_pow, Nat.cast_ofNat]
  have v := mul_le_mul_of_nonneg_left u h0.le
  rw [mul_add, mul_sub, mul_div_cancel₀ _ h0.ne'] at v
  nlinarith only [v, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h0.le, h0]

theorem b_envelope {s b B : ℝ} (hs : 8 ≤ s) (hb : 0 ≤ B)
    (h : (1-1/s)^2*B ≤ s/2-b+7/6) :
    s * B ≤ (s+5/2)*(s/2-b+7/6) := by
  have h0 : 0 < s := by linarith
  have c : s ≤ (s+5/2)*(1-1/s)^2 := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ s-8 by linarith) h0.le]
  exact (mul_le_mul_of_nonneg_right c hb).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by linarith))

theorem gap_polynomial {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : 2*a ≤ (a+8)*t) :
    0 < a^2*t - 113*a^2/60 + a*t^2 + 325*a*t/12 - 811*a/60 +
      21*t^2/2 + 699*t/4 + 549/10 := by
  have m := mul_le_mul_of_nonneg_right hu (show 0 ≤ a+19 by positivity)
  linarith only [m, sq_nonneg a, mul_nonneg ha ht, mul_nonneg ha (sq_nonneg t),
    sq_nonneg t, ht, ha]

theorem strict_weight_gap {s B : ℝ} (hs : 8 ≤ s) (hb : 0 ≤ B)
    (h : (1-1/s)^2*B ≤ s/2-Real.log (s^2)+7/6) :
    (2+2*s+Real.log (s^2))*B + (s-1)*Real.log (s^2)/2 <
      s^2 - (s+1)/20 - 2 * Real.log (s^2) - 1 := by
  have h0 : 0 < s := by linarith
  have hn := double_log_floor hs
  have ht : 0 ≤ Real.log (s^2)-4 := nonneg_of_mul_nonneg_right (by linarith : 0 ≤
    s*(Real.log (s^2)-4)) h0
  have g := gap_polynomial (show 0 ≤ s-8 by linarith) ht (by linarith)
  have m := mul_le_mul_of_nonneg_left (b_envelope hs hb h)
    (show 0 ≤ 2+2*s+Real.log (s^2) by linarith)
  apply lt_of_mul_lt_mul_left _ h0.le
  linarith only [m, g]

end EffectiveCharacterSumsAndLinnik
