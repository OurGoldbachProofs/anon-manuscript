module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.Interfaces
public import GRHPillars.MeParseval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open MeasureTheory Set Filter FourierTransform Complex
open scoped Topology

namespace Me

/-- The Mellin integral as a Fourier transform in logarithmic coordinates. -/
lemma synth_eq (c : ℝ) (A : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    synth c A x = (1 / (2 * Real.pi)) •
      ((↑(x ^ c : ℝ) : ℂ) * 𝓕 A (-(Real.log x / (2 * Real.pi)))) := by
  rw [synth, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have he : -2 * Real.pi * t * -(Real.log x / (2 * Real.pi)) = Real.log x * t := by
    field_simp [Real.pi_ne_zero]
  rw [he, ofReal_mul, ofReal_log hx.le, smul_eq_mul, ofReal_cpow hx.le,
    cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne') ((t:ℂ) * I),
    ← mul_assoc (Complex.log (x:ℂ))]
  ring

lemma fourier_cont {A : ℝ → ℂ} (hA : Integrable A) : Continuous (𝓕 A) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hA

lemma synth_cont (c : ℝ) {A : ℝ → ℂ} (hA : Integrable A) :
    ContinuousOn (synth c A) (Ioi 0) := by
  have hl : ContinuousOn (fun x => Real.log x) (Ioi (0:ℝ)) :=
    continuousOn_id.log fun _ hx => (mem_Ioi.mp hx).ne'
  have hp : ContinuousOn (fun x => x^c) (Ioi (0:ℝ)) :=
    continuousOn_id.rpow_const fun _ hx => Or.inl (mem_Ioi.mp hx).ne'
  apply ContinuousOn.congr _ (fun x hx => synth_eq c A (mem_Ioi.mp hx))
  exact (continuousOn_const (c := 1 / (2 * Real.pi))).smul
    ((continuous_ofReal.comp_continuousOn hp).mul
      ((fourier_cont hA).comp_continuousOn (hl.div_const _).neg))

lemma synth_sq (c : ℝ) (A : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    ‖synth c A x‖ ^ 2 =
    (1 / (2 * Real.pi)) ^ 2 * (x ^ c) ^ 2 * ‖𝓕 A (-(Real.log x / (2 * Real.pi)))‖ ^ 2 := by
  rw [synth_eq c A hx, norm_smul, norm_mul, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1/(2*Real.pi)), abs_of_pos (Real.rpow_pos_of_pos hx _)]
  ring

lemma synth_int (c : ℝ) {A : ℝ → ℂ} (hA : Integrable A) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t => A t * (x:ℂ)^((c:ℂ) + t * I)) := by
  apply (hA.norm.mul_const (x ^ c)).mono'
  · have hn := ofReal_ne_zero.mpr hx.ne'
    exact hA.aestronglyMeasurable.mul (by fun_prop)
  filter_upwards with t
  simp [norm_cpow_eq_rpow_re_of_pos hx]

lemma synth_sub (c : ℝ) {A B : ℝ → ℂ} (hA : Integrable A) (hB : Integrable B)
    {x : ℝ} (hx : 0 < x) :
    synth c A x - synth c B x = synth c (A - B) x := by
  simp only [synth, ← smul_sub, Pi.sub_apply, sub_mul,
    integral_sub (synth_int c hA hx) (synth_int c hB hx)]

/-- The spectral multiplier from taking one ordinary derivative. -/
def mult (c : ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ := A t * ((c:ℂ) + t * I)

lemma synth_deriv {c : ℝ} (hc : c ≤ 1) {A : ℝ → ℂ} (hA : Integrable A)
    (hm : Integrable (mult c A)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (synth c A) (synth (c-1) (mult c A) x) x := by
  let f (y t : ℝ) : ℂ := A t * (y:ℂ)^((c:ℂ) + t * I)
  let d (y t : ℝ) : ℂ := mult c A t * (y:ℂ)^((↑(c-1:ℝ):ℂ) + t * I)
  have db : ∀ᵐ t : ℝ ∂volume, ∀ y ∈ Ioi (x/2),
      ‖d y t‖ ≤ ‖mult c A t‖ * (x/2)^(c-1) := by
    filter_upwards with t y hy
    have hxy := mem_Ioi.mp hy
    have hy0 := (half_pos hx).trans hxy
    simp only [d, norm_mul, norm_cpow_eq_rpow_re_of_pos hy0, add_re, ofReal_re,
      mul_I_re, ofReal_im, neg_zero, add_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hx) hxy.le (sub_nonpos.mpr hc)) (norm_nonneg _)
  have df : ∀ᵐ t : ℝ ∂volume, ∀ y ∈ Ioi (x/2), HasDerivAt (fun u => f u t) (d y t) y := by
    filter_upwards with t y hy
    have hy0 := (half_pos hx).trans (mem_Ioi.mp hy)
    have he := ((hasDerivAt_id' (y:ℂ)).cpow_const (c := (c:ℂ) + t*I)
      (ofReal_mem_slitPlane.mpr hy0)).comp_ofReal.const_mul (A t)
    simpa only [d, f, mult, ofReal_sub, ofReal_one, mul_one, mul_assoc,
      sub_add_eq_add_sub] using he
  have hfi : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (f y) volume := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (synth_int c hA (mem_Ioi.mp hy)).aestronglyMeasurable
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := d)
    (Ioi_mem_nhds (half_lt_self hx)) hfi (synth_int c hA hx)
    (synth_int (c-1) hm hx).aestronglyMeasurable db
    (hm.norm.mul_const ((x/2)^(c-1))) df
  exact hi.2.const_smul (1 / (2 * Real.pi))

end Me
end
end GRHPillars
