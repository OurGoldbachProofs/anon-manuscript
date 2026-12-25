module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.CoKernel
public import GRHPillars.CoStrip

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Contour
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology

/-- The logarithmic factor costs at most half a power of the height. -/
theorem logHeight_sqrt (q : ℕ) [NeZero q] (t : ℝ) :
    logHeight q t ≤ (2 * (4 * (q : ℝ)) ^ (1 / 2 : ℝ)) * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have hbase : 2 * (q : ℝ) * (2 + |t|) ≤ 4 * q * (1 + |t|) := by
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (abs_nonneg t)]
  calc
    _ ≤ (2 * (q : ℝ) * (2 + |t|)) ^ (1 / 2 : ℝ) / (1 / 2) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    _ ≤ (4 * q * (1 + |t|)) ^ (1 / 2 : ℝ) / (1 / 2) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

/-- Uniform in the height, with constants allowed to depend on the cutoff and its width. -/
theorem kernel_quadratic {x h c : ℝ} (hx : 0 < x) (hh : 0 < h) (hc : 1/2 < c) (t : ℝ) :
    ‖Perron.kernel x h ((c : ℂ) + t * I)‖ ≤
      (9 * ((x+h)^(c+1) + x^(c+1)) / h) / (1+|t|)^2 := by
  let z : ℂ := (c : ℂ) + t * I
  have hzr : z.re = c := by simp [z]
  have hzi : z.im = t := by simp [z]
  have hu : 1 + |t| ≤ 3 * ‖z‖ := by
    have hr := re_le_norm z
    have hi := abs_im_le_norm z
    rw [hzr] at hr
    rw [hzi] at hi
    linarith
  have hv : 1 + |t| ≤ 3 * ‖z+1‖ := by
    have hr := re_le_norm (z+1)
    have hi := abs_im_le_norm (z+1)
    rw [add_re, hzr, one_re] at hr
    rw [add_im, hzi, one_im, add_zero] at hi
    linarith
  have hden : h * (1 + |t|)^2 / 9 ≤ h * ‖z‖ * ‖z+1‖ := by
    calc
      _ ≤ h * ((3 * ‖z‖) * (3 * ‖z+1‖)) / 9 := by rw [sq]; gcongr
      _ = _ := by ring
  have hk := Perron.norm_kernel_le_tail hx hh (s := z)
  rw [hzr] at hk
  refine hk.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq ?_)
  field_simp

theorem line_integrable {q : ℕ} [NeZero q] {c x h A : ℝ} (hc : 1/2 < c) (hx : 0 < x)
    (hh : 0 < h) (hA : 0 ≤ A) {B : ℝ → ℂ} (hb : Continuous B)
    (hlim : ∀ t, ‖B t‖ ≤ A * logHeight q t) :
    Integrable (fun t : ℝ => B t * Perron.kernel x h ((c : ℂ) + t * I)) := by
  let D := 2 * (4 * (q : ℝ)) ^ (1 / 2 : ℝ)
  let E := 9 * ((x+h)^(c+1) + x^(c+1)) / h
  have hw : Integrable (fun t : ℝ => (1+|t|)^(-(3/2 : ℝ))) := by
    have hw' := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3/2) (by norm_num)
    simpa only [Real.norm_eq_abs] using hw'
  have hk : Integrable (fun t : ℝ => Perron.kernel x h ((c : ℂ) + t * I)) :=
    Perron.kernel_verticalIntegrable hx hh (by linarith)
  apply (hw.const_mul (A * D * E)).mono' (hb.aestronglyMeasurable.mul hk.aestronglyMeasurable)
  filter_upwards with t
  have hp : 0 < 1 + |t| := by positivity
  rw [Pi.mul_apply, norm_mul]
  calc
    _ ≤ (A * (D * (1 + |t|) ^ (1 / 2 : ℝ))) * (E / (1 + |t|) ^ 2) :=
      mul_le_mul ((hlim t).trans (mul_le_mul_of_nonneg_left (logHeight_sqrt q t) hA))
        (kernel_quadratic hx hh hc t) (norm_nonneg _) (by dsimp [D]; positivity)
    _ = A * D * E * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|)^2) := by ring
    _ = _ := by
      have he : -(3/2 : ℝ) = 1/2 - 2 := by norm_num
      rw [he, Real.rpow_sub hp, Real.rpow_two]

end
end GRHPillars.Contour
