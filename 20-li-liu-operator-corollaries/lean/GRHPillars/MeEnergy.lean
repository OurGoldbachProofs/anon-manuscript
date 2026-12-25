module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.MeSynthesis

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open MeasureTheory Set Filter FourierTransform Complex
open scoped Topology

namespace Me

/-- After the substitution `u = log x / (2π)`, the interval is bounded by
the full Fourier energy. -/
lemma log_energy {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {A : ℝ → ℂ}
    (hA : Integrable A) (h2 : MemLp A 2) :
    (∫ x in a..b, ‖𝓕 A (-(Real.log x / (2 * Real.pi)))‖^2 * (x⁻¹ / (2 * Real.pi))) ≤
    ∫ t, ‖A t‖^2 := by
  let p := 2 * Real.pi
  have hp : 0 < p := by unfold p; positivity
  let f (x : ℝ) := Real.log x / p
  let g (y : ℝ) := ‖𝓕 A (-y)‖^2
  have hg : Continuous g :=
    ((fourier_cont hA).comp continuous_neg).norm.pow 2
  have hx : ∀ x ∈ uIcc a b, 0 < x :=
    fun x h => ha.trans_le ((uIcc_of_le hab ▸ h : x ∈ Icc a b).1)
  have hd : ∀ x ∈ uIcc a b, HasDerivAt f (x⁻¹ / p) x :=
    fun x h => (Real.hasDerivAt_log (hx x h).ne').div_const p
  have hc : ContinuousOn (fun x : ℝ => x⁻¹ / p) (uIcc a b) :=
    (continuousOn_id.inv₀ (fun x h => (hx x h).ne')).div_const p
  have hfab : f a ≤ f b := div_le_div_of_nonneg_right (Real.log_le_log ha hab) hp.le
  obtain ⟨hF, he⟩ := plancherel_L1_L2 A hA h2
  have hI := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  calc
    _ = ∫ y in f a..f b, g y := intervalIntegral.integral_comp_mul_deriv hd hc hg
    _ ≤ ∫ y, g y := by
      rw [intervalIntegral.integral_of_le hfab]
      exact setIntegral_le_integral hI.comp_neg (Eventually.of_forall fun y => sq_nonneg _)
    _ = _ := (integral_neg_eq_self (fun y => ‖𝓕 A y‖ ^ 2) volume).trans he

lemma synth_point {c x B : ℝ} (A : ℝ → ℂ) (hx : 0 < x)
    (hb : (x ^ c)^2 * x ≤ B) :
    ‖synth c A x‖^2 ≤ B * (‖𝓕 A (-(Real.log x / (2 * Real.pi)))‖^2 * (x⁻¹ / (2 * Real.pi))) := by
  let p := 2 * Real.pi
  have hp : 1 ≤ p := by unfold p; linarith [Real.pi_gt_three]
  have hp0 := zero_lt_one.trans_le hp
  rw [synth_sq c A hx]
  let y := ‖𝓕 A (-(Real.log x / p))‖^2
  change (1/p)^2 * (x^c)^2 * y ≤ B * (y * (x⁻¹ / p))
  have hy : 0 ≤ y := sq_nonneg _
  calc
    _ = ((x ^ c)^2 * x / p) * (y * (x⁻¹ / p)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_self (by positivity : 0 ≤ (x ^ c)^2 * x) hp).trans hb) (by positivity)

/-- Local Mellin Plancherel with a bound for the weight including the Jacobian. -/
lemma synth_energy {a b c B : ℝ} (ha : 0 < a) (hab : a ≤ b) {A : ℝ → ℂ}
    (hA : Integrable A) (h2 : MemLp A 2) (hB : 0 ≤ B)
    (h : ∀ x ∈ Icc a b, (x ^ c)^2 * x ≤ B) :
    (∫ x in a..b, ‖synth c A x‖^2) ≤ B * ∫ t, ‖A t‖^2 := by
  have hx : ∀ x ∈ uIcc a b, 0 < x :=
    fun x h => ha.trans_le ((uIcc_of_le hab ▸ h : x ∈ Icc a b).1)
  have hc : ContinuousOn (synth c A) (uIcc a b) :=
    (synth_cont c hA).mono (fun x h => hx x h)
  have hl : ContinuousOn (fun x => Real.log x) (uIcc a b) :=
    continuousOn_id.log fun x h => (hx x h).ne'
  have hf := (fourier_cont hA).comp_continuousOn (hl.div_const (2 * Real.pi)).neg
  have hd : ContinuousOn (fun x : ℝ => x⁻¹ / (2 * Real.pi)) (uIcc a b) :=
    (continuousOn_id.inv₀ (fun x h => (hx x h).ne')).div_const _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_energy ha hab hA h2) hB)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab (hc.norm.pow 2).intervalIntegrable
    (continuousOn_const.mul ((hf.norm.pow 2).mul hd)).intervalIntegrable
    (fun x hx => synth_point A (ha.trans_le hx.1) (h x hx))

end Me
end
end GRHPillars
