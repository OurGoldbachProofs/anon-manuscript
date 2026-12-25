module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.Spectrum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Sharp
noncomputable section
open Complex

/-- The change in the numerator gains a factor of the ramp width. -/
theorem numerator_variation {w d : ℝ} {s : ℂ} (hw : 0 < w) (hw' : w ≤ 1)
    (hd : 0 < d) (hs : s.re ≤ 1) :
    ‖((1+w : ℝ):ℂ)^(s + d * I + 1) - ((1+w : ℝ):ℂ)^(s+1)‖ ≤ 4 * (d*w) := by
  have hp : 0 < 1+w := by positivity
  have he : ‖((1+w : ℝ):ℂ)^(s+1)‖ ≤ 4 := by
    rw [norm_cpow_eq_rpow_re_of_pos hp, add_re, one_re]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+w)
      (by linarith : s.re + 1 ≤ 2)).trans ?_
    rw [Real.rpow_two]
    nlinarith
  have he' : ‖((1+w : ℝ):ℂ)^((d:ℂ) * I) - 1‖ ≤ d*w := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'), ← ofReal_log hp.le,
      show (Real.log (1+w):ℂ) * (d * I) = I * (↑(d * Real.log (1+w)) : ℂ) by
        rw [ofReal_mul]; ring]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd.le (Real.log_nonneg (by linarith)))]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hp]) hd.le
  rw [show s + d * I + 1 = (s+1) + d * I by ring, cpow_add _ _ (ofReal_ne_zero.mpr hp.ne'),
    ← mul_sub_one, norm_mul]
  exact mul_le_mul he he' (norm_nonneg _) (by norm_num)

theorem kernel_mul {w : ℝ} (hw : 0 < w) {s : ℂ} (hs : 0 < s.re) :
    perron 1 w s * ((w:ℂ) * s * (s+1)) = ((1+w : ℝ):ℂ)^(s+1) - 1 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [perron, ofReal_one, one_cpow, div_mul_cancel₀ _ (mul_ne_zero
    (mul_ne_zero (ofReal_ne_zero.mpr hw.ne') h0) (Perron.shift_nonzero hs))]

theorem kernel_difference {w : ℝ} {s z : ℂ} (hw : 0 < w) (hs : 0 < s.re) (hz : 0 < z.re) :
    (perron 1 w z - perron 1 w s) * ((w:ℂ) * z * (z+1)) =
      (((1+w : ℝ):ℂ)^(z+1) - ((1+w : ℝ):ℂ)^(s+1)) -
      perron 1 w s * (w:ℂ) * (z-s) * (z+s+1) := by
  rw [sub_mul, kernel_mul hw hz]
  linear_combination -kernel_mul hw hs

/-- A vertical difference has quadratic decay in the height, even in the
region where the original kernel is only bounded by one inverse power. -/
theorem kernel_variation_sq {X : ℝ} (hX : 8 ≤ X) (t : ℝ) :
    ‖perron 1 (width X) ((line X : ℂ) + ((t+gap X : ℝ):ℂ)*I) -
      perron 1 (width X) ((line X : ℂ) + t*I)‖ * (1+|t|)^2 ≤ 448 * gap X := by
  let w := width X
  let d := gap X
  let u := 1 + |t|
  let s := (line X : ℂ) + t*I
  let z := (line X : ℂ) + ((t+d : ℝ):ℂ)*I
  have hw : 0 < w := (width_ok hX).1
  have hw' : w ≤ 1 := (width_ok hX).2
  have hd : 0 < d := gap_pos hX
  have hd' : d ≤ 1/4 := gap_le hX
  have hu : 0 < u := by unfold u; positivity
  have hl := line_mem hX
  have hs : s.re = line X := by simp [s]
  have hz : z.re = line X := by simp [z]
  have he : z = s + d * I := by simp [z, s, add_mul, add_assoc]
  have hdiff : ‖z - s‖ = d := by
    rw [he, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd]
  have hs' : ‖s‖ ≤ u := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < line X)]
    unfold u
    linarith
  have hz' : ‖z + s + 1‖ ≤ 4 * u := by
    have ha : 1 ≤ u := le_add_of_nonneg_right (abs_nonneg _)
    have hb : ‖z‖ ≤ ‖s‖ + d := by
      rw [← hdiff]
      simpa only [add_sub_cancel] using norm_add_le s (z - s)
    linarith [norm_add_le (z+s) 1, norm_add_le z s, norm_one (α := ℂ)]
  have hlower : u ≤ 4*‖z‖ ∧ u ≤ 4*‖z+1‖ := by
    have hh : |t| ≤ |t+d| + d := by
      simpa only [add_sub_cancel_right, abs_of_pos hd] using abs_sub (t+d) d
    have ha := re_le_norm z
    have hb := re_le_norm (z+1)
    rw [hz] at ha
    rw [add_re, one_re, hz] at hb
    obtain ⟨h₁,h₂⟩ := denom hX (t+d)
    change 1 + |t+d| ≤ 3*‖z‖ at h₁
    change 1 + |t+d| ≤ 3*‖z+1‖ at h₂
    unfold u
    constructor <;> linarith
  have ha : ‖((1+w : ℝ):ℂ)^(z+1) - ((1+w : ℝ):ℂ)^(s+1)‖ ≤ 4 * (d*w) := by
    rw [he]
    exact numerator_variation hw hw' hd (by linarith)
  have hb : ‖perron 1 w s * (w:ℂ) * (z-s) * (z+s+1)‖ ≤ 24 * (d*w) := by
    rw [norm_mul, norm_mul, norm_mul, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    have hm : ‖perron 1 w s‖ * u ≤ 6 := (ramp_bounds hX t).1
    calc
      _ ≤ ‖perron 1 w s‖ * w * d * (4*u) := by gcongr
      _ = (‖perron 1 w s‖ * u) * (4 * (d*w)) := by ring
      _ ≤ 6 * (4 * (d*w)) := by gcongr
      _ = _ := by ring
  have hc : ‖perron 1 w z - perron 1 w s‖ * (w * ‖z‖ * ‖z+1‖) ≤ 28 * (d*w) := by
    have h := norm_sub_le (((1+w : ℝ):ℂ)^(z+1) - ((1+w : ℝ):ℂ)^(s+1))
      (perron 1 w s * (w:ℂ) * (z-s) * (z+s+1))
    rw [← kernel_difference hw (by linarith) (by linarith), norm_mul,
      norm_mul (↑w * z) (z+1), norm_mul (w:ℂ) z, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw] at h
    exact h.trans (by linarith)
  change ‖perron 1 w z - perron 1 w s‖ * u^2 ≤ 448 * d
  apply le_of_mul_le_mul_right _ hw
  calc
    _ ≤ ‖perron 1 w z - perron 1 w s‖ * ((4*‖z‖)*(4*‖z+1‖)) * w := by
      rw [sq]; gcongr; exact hlower.1; exact hlower.2
    _ = 16 * (‖perron 1 w z - perron 1 w s‖ * (w * ‖z‖ * ‖z+1‖)) := by ring
    _ ≤ 16 * (28 * (d*w)) := by gcongr
    _ = _ := by ring

theorem kernel_variation {X : ℝ} (hX : 8 ≤ X) (t : ℝ) :
    ‖perron 1 (width X) ((line X : ℂ) + ((t+gap X : ℝ):ℂ)*I) -
      perron 1 (width X) ((line X : ℂ) + t*I)‖ * (1+|t|) * (1+|t|)^(2*gap X) ≤
        448 * gap X := by
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (abs_nonneg t) : 1 ≤ 1 + |t|)
      (by linarith [gap_le hX] : 2*gap X ≤ 1)) (by positivity)) (norm_nonneg _)) ?_
  rw [← sq]
  exact kernel_variation_sq hX t

end
end GRHPillars.Sharp
