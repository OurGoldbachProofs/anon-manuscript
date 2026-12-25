module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.CoKernel
public import GRHPillars.CoRegularized

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/- Adapted from GrhWindowsShort.lean (Goldbach PR #43, Apache-2.0).
   Original endpoint by dingpengcheng323-droid. See REPORT.md for revisions and ranges. -/

namespace GRHPillars

open Complex Filter MeasureTheory
open scoped Interval

namespace Contour

open Filter Set
open scoped Topology

theorem horizontal_log_sq_le {q t : ℝ} (hq : 1 ≤ q) (ht : 1 ≤ |t|) :
    Real.log (2 * q * (2 + |t|)) ^ 2 ≤ 24 * q * |t| := by
  let v : ℝ := 2 * q * (2 + |t|)
  have hq₀ : 0 < q := by linarith only [hq]
  have hv₁ : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by linarith only [hq])
    (by linarith only [ht])
  have hv₀ := zero_le_one.trans hv₁
  have hsqrt : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv₀
  have hlog : Real.log v ≤ 2 * Real.sqrt v := calc
    _ = Real.log ((Real.sqrt v) ^ 2) := by rw [hsqrt]
    _ = 2 * Real.log (Real.sqrt v) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (Real.sqrt_nonneg _)) (by norm_num)
  change Real.log v ^ 2 ≤ 24 * q * |t|
  calc
    _ ≤ (2 * Real.sqrt v) ^ 2 :=
      (sq_le_sq₀ (Real.log_nonneg hv₁) (by positivity)).mpr hlog
    _ = 4 * v := by nlinarith only [hsqrt]
    _ = (8 * q) * (2 + |t|) := by dsimp [v]; ring
    _ ≤ (8 * q) * (3 * |t|) := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
    _ = _ := by ring

theorem norm_horizontal_kernel_le {x h σ t : ℝ} (hx : 1 ≤ x) (hh : 0 < h)
    (hσ : σ ≤ 2) (ht : 1 ≤ |t|) :
    ‖Perron.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((x + h) ^ 3 + x ^ 3) / (h * |t| ^ 2) := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hzRe : z.re = σ := by simp [z]
  have hzIm : z.im = t := by simp [z]
  have hzNextIm : (z + 1).im = t := by simp [hzIm]
  have hAbs₀ : 0 < |t| := zero_lt_one.trans_le ht
  have htZ : |t| ≤ ‖z‖ := by simpa only [hzIm] using Complex.abs_im_le_norm z
  have htZNext : |t| ≤ ‖z + 1‖ := by simpa only [hzNextIm] using Complex.abs_im_le_norm (z + 1)
  have hExp : z.re + 1 ≤ (3 : ℝ) := by linarith only [hzRe, hσ]
  have hXOne : (1 : ℝ) ≤ x := by linarith only [hx]
  have hXHOne : (1 : ℝ) ≤ x + h := by linarith only [hx, hh]
  have hNum : (x + h) ^ (z.re + 1) + x ^ (z.re + 1) ≤ (x + h) ^ 3 + x ^ 3 := by
    have h := add_le_add (Real.rpow_le_rpow_of_exponent_le hXHOne hExp)
      (Real.rpow_le_rpow_of_exponent_le hXOne hExp)
    simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] using h
  have hDen : h * |t| ^ 2 ≤ h * ‖z‖ * ‖z + 1‖ := calc
    _ = h * (|t| * |t|) := by rw [pow_two]
    _ ≤ h * (‖z‖ * ‖z + 1‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul htZ htZNext (abs_nonneg _) (norm_nonneg _)) hh.le
    _ = _ := by ring
  change ‖Perron.kernel x h z‖ ≤ ((x + h) ^ 3 + x ^ 3) / (h * |t| ^ 2)
  calc
    _ ≤ ((x + h) ^ (z.re + 1) + x ^ (z.re + 1)) / (h * ‖z‖ * ‖z + 1‖) :=
      Perron.norm_kernel_le_tail (by linarith only [hx]) hh
    _ ≤ ((x + h) ^ 3 + x ^ 3) / (h * ‖z‖ * ‖z + 1‖) :=
      div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen

/-- On a horizontal segment `[a,2]+it`, a logarithm-square bound on `f` and the quadratic
decay of the Mellin kernel give a bound on the integral proportional to `1/|t|`. -/
theorem norm_horizontal_kernel_integral_le {x h a q A t : ℝ} (hx : 1 ≤ x) (hh : 0 < h)
    (ha : a ≤ 2) (hq : 1 ≤ q) (hA : 0 ≤ A) (ht : 1 ≤ |t|) (f : ℂ → ℂ)
    (hf : ∀ σ ∈ Set.Icc a (2 : ℝ),
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ A * Real.log (2 * q * (2 + |t|)) ^ 2) :
    ‖∫ σ in a..2, f ((σ : ℂ) + (t : ℂ) * Complex.I) *
      Perron.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((2 - a) * (A * (24 * q) * ((x + h) ^ 3 + x ^ 3) / h)) / |t| := by
  let B := (x + h) ^ 3 + x ^ 3
  let C := A * (24 * q) * B / h
  have hx₀ : 0 < x := by linarith only [hx]
  have hAbs₀ : 0 < |t| := zero_lt_one.trans_le ht
  have hBound (σ : ℝ) (hσ : σ ∈ Set.uIoc a (2 : ℝ)) :
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I) *
        Perron.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / |t| := by
    rw [Set.uIoc_of_le ha] at hσ
    let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hK : ‖Perron.kernel x h z‖ ≤ B / (h * |t| ^ 2) :=
      norm_horizontal_kernel_le hx hh hσ.2 ht
    have hF : ‖f z‖ ≤ A * Real.log (2 * q * (2 + |t|)) ^ 2 := hf σ ⟨hσ.1.le, hσ.2⟩
    have hLog := mul_le_mul_of_nonneg_left (horizontal_log_sq_le hq ht) hA
    change ‖f z * Perron.kernel x h z‖ ≤ C / |t|
    calc
      _ = ‖f z‖ * ‖Perron.kernel x h z‖ := norm_mul _ _
      _ ≤ (A * Real.log (2 * q * (2 + |t|)) ^ 2) * (B / (h * |t| ^ 2)) :=
        mul_le_mul hF hK (norm_nonneg _) (by positivity)
      _ ≤ (A * (24 * q * |t|)) * (B / (h * |t| ^ 2)) :=
        mul_le_mul_of_nonneg_right hLog (by dsimp [B]; positivity)
      _ = _ := by
        dsimp [C, B]
        field_simp [hh.ne', hAbs₀.ne']
  change ‖∫ σ in a..2, f ((σ : ℂ) + (t : ℂ) * Complex.I) *
    Perron.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ((2 - a) * C) / |t|
  calc
    _ ≤ (C / |t|) * |2 - a| := intervalIntegral.norm_integral_le_of_norm_le_const hBound
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr ha)]; ring

/-- The smoothed horizontal contour contributions tend to zero along any filter of heights
escaping in absolute value and satisfying a uniform logarithm-square bound. -/
theorem tendsto_horizontal_kernel_integral_zero {ι : Type*} {l : Filter ι}
    {x h a q A : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (ha : a ≤ 2) (hq : 1 ≤ q) (hA : 0 ≤ A)
    (f : ℂ → ℂ) (u : ι → ℝ) (hu : Tendsto (fun i ↦ |u i|) l atTop)
    (hf : ∀ᶠ i in l, ∀ σ ∈ Set.Icc a (2 : ℝ),
      ‖f ((σ : ℂ) + (u i : ℂ) * Complex.I)‖ ≤ A * Real.log (2 * q * (2 + |u i|)) ^ 2) :
    Tendsto (fun i ↦ ∫ σ in a..2, f ((σ : ℂ) + (u i : ℂ) * Complex.I) *
      Perron.kernel x h ((σ : ℂ) + (u i : ℂ) * Complex.I)) l (𝓝 0) := by
  let C := (2 - a) * (A * (24 * q) * ((x + h) ^ 3 + x ^ 3) / h)
  have hInv : Tendsto (fun i ↦ (|u i|)⁻¹) l (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hu
  have hLimit : Tendsto (fun i ↦ C / |u i|) l (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι ↦ C) l (𝓝 C)).mul hInv
  refine squeeze_zero_norm' ?_ hLimit
  filter_upwards [hu.eventually_ge_atTop 1, hf] with i hHeight hF
  exact norm_horizontal_kernel_integral_le hx hh ha hq hA hHeight f hF

end Contour

end GRHPillars
