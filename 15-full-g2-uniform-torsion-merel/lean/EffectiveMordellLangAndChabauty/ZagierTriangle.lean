module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open Real
open scoped goldenRatio

/-- The auxiliary factor measuring the exceptional pair. -/
theorem unitTriangle_identity (x y : ℂ) (h : x + y = 1) :
    ‖1 - x*y‖ ^ 2 =
      (‖x‖ ^ 2) ^ 2 + (‖y‖ ^ 2) ^ 2 + 1 - ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  rw [show y = 1 - x by linear_combination h]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
  ring

theorem unitTriangle_sorted {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : d ^ 2 = a ^ 2 + b ^ 2 + 1 - a * b - a - b) :
    a*b + max a 1 * max b 1 * d ≤ (max a 1 * max b 1) ^ 2 := by
  have hb := ha.trans hab
  rcases le_total b 1 with hb1 | hb1
  · have ha1 := hab.trans hb1
    have hd' : d ≤ 1-a := by
      nlinarith only [hd, sub_nonneg.mpr ha1, mul_nonneg (sub_nonneg.mpr hab)
        (sub_nonneg.mpr hb1)]
    rw [max_eq_right ha1, max_eq_right hb1]
    nlinarith only [hd', mul_le_mul_of_nonneg_left hb1 ha]
  rcases le_total a 1 with ha1 | ha1
  · have hd' : d ≤ b-a := by
      nlinarith only [hd, sub_nonneg.mpr hab,
        mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
    rw [max_eq_right ha1, max_eq_left hb1]
    nlinarith only [mul_le_mul_of_nonneg_left hd' hb]
  · have hd' : d ≤ b-1 := by
      nlinarith only [hd, sub_nonneg.mpr hb1,
        mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hab)]
    rw [max_eq_left ha1, max_eq_left hb1]
    have hs : d ≤ a*b-1 := by nlinarith only [hd', mul_le_mul_of_nonneg_right ha1 hb]
    nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ha hb)]

/-- The two positive quantities to which we apply log tangents sum to at most one
after division by the fourth power of the product of the local heights. -/
theorem unitTriangle_bound {x y : ℂ} (h : x + y = 1) :
    ‖x*y‖ ^ 2 + (max ‖x‖ 1 * max ‖y‖ 1) ^ 2 * ‖1 - x*y‖ ≤
      ((max ‖x‖ 1 * max ‖y‖ 1) ^ 2) ^ 2 := by
  have maxSq (z : ℂ) : max ‖z‖ 1 ^ 2 = max (‖z‖ ^ 2) 1 := by
    rcases le_total ‖z‖ 1 with hz | hz
    · rw [max_eq_right hz, max_eq_right (show ‖z‖ ^ 2 ≤ 1 by
        nlinarith [norm_nonneg z]), one_pow]
    · rw [max_eq_left hz, max_eq_left (show 1 ≤ ‖z‖ ^ 2 by nlinarith)]
  rw [norm_mul, mul_pow, mul_pow, maxSq, maxSq]
  rcases le_total (‖x‖ ^ 2) (‖y‖ ^ 2) with hc | hc
  · exact unitTriangle_sorted (sq_nonneg _) hc (unitTriangle_identity x y h)
  · rw [mul_comm (‖x‖ ^ 2), mul_comm (max (‖x‖ ^ 2) 1), mul_comm x]
    exact unitTriangle_sorted (sq_nonneg _) hc (unitTriangle_identity y x
      ((add_comm y x).trans h))

/-- The tangent points are the inverse square and the inverse of the golden ratio. -/
theorem goldenTangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : u + v ≤ 1) :
    (2 + φ) * log φ + log u + φ * log v ≤ 0 := by
  have hp := goldenRatio_pos
  have hx := log_le_sub_one_of_pos (mul_pos (pow_pos hp 2) hu)
  have hy := log_le_sub_one_of_pos (mul_pos hp hv)
  rw [log_mul (pow_pos hp _).ne' hu.ne', log_pow] at hx
  rw [log_mul hp.ne' hv.ne'] at hy
  norm_num only [Nat.cast_ofNat] at hx
  linarith only [hx, mul_le_mul_of_nonneg_left hy hp.le, goldenRatio_sq,
    mul_le_mul_of_nonneg_left hs (sq_nonneg φ)]

theorem zagier_arch_bound {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < M)
    (h : a ^ 2 + M ^ 2 * b ≤ (M ^ 2) ^ 2) :
    (2 + φ) * log φ + 2 * log a + φ * log b ≤ (4 + 2*φ) * log M := by
  have hp : 0 < M ^ 2 := pow_pos hm _
  have hq : 0 < (M ^ 2) ^ 2 := pow_pos hp _
  have hs : a ^ 2 / (M ^ 2) ^ 2 + b / M ^ 2 ≤ 1 := by
    rw [← mul_div_mul_left b (M ^ 2) hp.ne', ← sq (M ^ 2), ← add_div]
    exact div_le_one_of_le₀ h hq.le
  have hz := goldenTangent (div_pos (pow_pos ha 2) hq) (div_pos hb hp) hs
  rw [log_div (pow_pos ha _).ne' hq.ne', log_div hb.ne' hp.ne', log_pow, log_pow,
    log_pow] at hz
  norm_num only [Nat.cast_ofNat] at hz
  linarith only [hz]

#print axioms unitTriangle_identity
#print axioms unitTriangle_sorted
#print axioms unitTriangle_bound
#print axioms goldenTangent
#print axioms zagier_arch_bound

end EffectiveMordellLangAndChabauty
