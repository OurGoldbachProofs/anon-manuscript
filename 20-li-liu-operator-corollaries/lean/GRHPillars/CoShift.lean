module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.Interfaces
public import GRHPillars.CoLocal
public import GRHPillars.CoVertical
public import GRHPillars.CoSide
public import GRHPillars.CoRectangle

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval Classical

namespace Contour
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Only the pole of the principal character can lie between the two lines.
Subtract it by taking the divided difference of the kernel. -/
theorem rect_pole (hg : GRH) {c T x h : ℝ} (hc : 1/2 < c) (hc' : c ≤ 3/4)
    (ht : 0 < T) (hx : 0 < x) (hh : 0 < h) :
    rectBoundaryIntegral (fun z => contourLog χ z * Perron.kernel x h z) c 2 (-T) T =
      2 * (Real.pi : ℂ) * I * (principalFlag χ * Perron.kernel x h 1) := by
  let U := Icc c 2 ×ℂ Icc (-T) T
  let K := Perron.kernel x h
  let J (z : ℂ) := -logDeriv (regularizedL χ) z * K z + principalFlag χ * dslope K 1 z
  let S : Finset ℂ := {1}
  let r : ℂ → ℂ := fun _ => principalFlag χ * K 1
  have hJ : AnalyticOnNhd ℂ J U := by
    intro z hz
    have hz' : 1/2 < z.re := hc.trans_le hz.1.1
    have hK : AnalyticAt ℂ K z :=
      Perron.kernel_analytic hx hh z (show 0 < z.re by linarith)
    exact ((analytic_logDeriv χ hg hz').neg.mul hK).add (analyticAt_const.mul (hK.dslope 1))
  have hdiff : ∀ z ∈ (Ioo c 2 ×ℂ Ioo (-T) T) \ (S : Set ℂ), DifferentiableAt ℂ J z := by
    intro z hz
    have hor := mem_reProdIm.mp hz.1
    exact (hJ z (mem_reProdIm.mpr ⟨Ioo_subset_Icc_self hor.1, Ioo_subset_Icc_self hor.2⟩)).differentiableAt
  have hinterior : ∀ z ∈ S, c < z.re ∧ z.re < 2 ∧ -T < z.im ∧ z.im < T := by
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    rw [one_re, one_im]
    exact ⟨by linarith, by norm_num, neg_lt_zero.mpr ht, ht⟩
  have hdecomp : EqOn (fun z => contourLog χ z * K z)
      (fun z => J z + ∑ p ∈ S, r p / (z - p)) (U \ (S : Set ℂ)) := by
    intro z hz
    have hne : z ≠ (1 : ℂ) := fun e => hz.2 (Finset.mem_singleton.mpr e)
    have hds : dslope K 1 z = (K z - K 1) / (z - 1) := by
      apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
      simpa only [smul_eq_mul, mul_comm] using sub_smul_dslope K 1 z
    simp only [S, Finset.sum_singleton, r, J, hds, contourLog]
    ring
  simpa only [S, Finset.sum_singleton] using rectBoundaryIntegral_eq_sum_residues
    (by linarith : c ≤ 2) (by linarith : -T ≤ T) _ J S r hinterior hJ.continuousOn hdiff hdecomp

/-- Both horizontal integrals vanish, with arbitrary real endpoint and smoothing width. -/
theorem side_limit (hg : GRH) {C c x h : ℝ} (hpos : 0 < C)
    (hC : UniformDirichletLogDerivative C) (hc : 1/2 < c) (hc' : c ≤ 3/4)
    (hx : 1 ≤ x) (hh : 0 < h) (u : ℝ → ℝ) (hu : Tendsto (fun t => |u t|) atTop atTop) :
    Tendsto (fun t => ∫ σ in c..2, contourLog χ (σ + u t * I) *
      Perron.kernel x h (σ + u t * I)) atTop (𝓝 0) := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hd := sub_pos.mpr hc
  apply tendsto_horizontal_kernel_integral_zero
    (A := (C + 4) * (1 + (c-1/2)⁻¹)) hx hh (by linarith) hq (by positivity) _ u hu
  filter_upwards [hu.eventually_ge_atTop 1] with t ht
  exact contour_side_bound χ hg hpos hC hc ht

set_option maxHeartbeats 1500000 in
theorem shift_line (hg : GRH) {C c x h : ℝ} (hpos : 0 < C)
    (hC : UniformDirichletLogDerivative C) (hc : 1/2 < c) (hc' : c ≤ 3/4)
    (hx : 1 ≤ x) (hh : 0 < h) :
    (∫ t : ℝ, (-logDeriv (DirichletCharacter.LFunction χ) (2 + t * I)) *
      Perron.kernel x h (2 + t * I)) =
      (∫ t : ℝ, contourLog χ (c + t * I) * Perron.kernel x h (c + t * I)) +
        (2 * Real.pi) • (principalFlag χ * Perron.kernel x h 1) := by
  let F (z : ℂ) := contourLog χ z * Perron.kernel x h z
  let left (t : ℝ) := F (c + t * I)
  let right (t : ℝ) := F (2 + t * I)
  let side (t : ℝ) := ∫ σ : ℝ in c..2, F (σ + t * I)
  let pole := principalFlag χ * Perron.kernel x h 1
  have hx0 := zero_lt_one.trans_le hx
  have hd := sub_pos.mpr hc
  have hintL : Integrable left := by
    apply line_integrable (q := q) (A := (C + 4) * (1 + (c-1/2)⁻¹)) hc hx0 hh
      (by positivity) (continuous_contour χ hg hc hc')
    intro t
    rw [mul_right_comm]
    exact contour_line_bound χ hg hC hc hc' t
  have hintR : Integrable right := by
    simpa only [right, F, contour_right] using Perron.integrable_twist_vertical χ hx0 hh
  have hplus : Tendsto side atTop (𝓝 0) := by
    apply side_limit χ hg hpos hC hc hc' hx hh (fun t => t)
    exact tendsto_atTop_mono (fun t => le_abs_self t) tendsto_id
  have hminus : Tendsto (fun t => side (-t)) atTop (𝓝 0) := by
    apply side_limit χ hg hpos hC hc hc' hx hh (fun t => -t)
    simp only [abs_neg]
    exact tendsto_atTop_mono (fun t => le_abs_self t) tendsto_id
  have herror : Tendsto (fun t => I * (side (-t) - side t)) atTop (𝓝 0) := by
    simpa only [sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => I) atTop (𝓝 I)).mul (hminus.sub hplus)
  have hLo : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
  have hHi : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  have hR := intervalIntegral_tendsto_integral hintR hLo hHi
  have hL := intervalIntegral_tendsto_integral hintL hLo hHi
  have hsum := (hL.add_const ((2 * Real.pi) • pole)).add herror
  have heq : (∫ t : ℝ, right t) = (∫ t : ℝ, left t) + (2 * Real.pi) • pole + 0 := by
    refine tendsto_nhds_unique hR (hsum.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    have hr := right_vertical_integral_of_rect (rect_pole χ hg hc hc' ht hx0 hh)
    simpa only [F, right, left, side, pole, ofReal_ofNat, Complex.real_smul, ofReal_mul]
      using hr.symm
  simpa only [right, F, contour_right, left, pole, add_zero] using heq

end Contour

open Contour

/-- Smoothed Mellin inversion on any of the shifted lines, uniformly in the modulus. -/
theorem shiftBound (h : PrimitiveGRH) : ShiftBound := by
  have hg := all_of_primitive h
  obtain ⟨C, hpos, hC⟩ := uniform_dirichlet_log_control
  refine ⟨C + 4, by positivity, ?_⟩
  intro q _ χ c hc hc'
  refine ⟨_, continuous_contour χ hg hc hc', contour_line_bound χ hg hC hc hc', ?_⟩
  intro x w hx hw
  have hramp (n : ℕ) : ramp x w n = Perron.cutoff x w n := by
    simp only [ramp, Perron.cutoff, Perron.triangle, ofReal_sub]
  have hflag : (if χ = 1 then (1 : ℂ) else 0) = principalFlag χ := by
    by_cases hχ : χ = 1 <;> simp [principalFlag, hχ]
  have hcoeff (n : ℕ) : χ n * (ArithmeticFunction.vonMangoldt n : ℂ) = Perron.twistedCoefficient χ n := rfl
  simp_rw [hramp, hcoeff, hflag]
  rw [Perron.smoothed_twist_eq_vertical χ (zero_lt_one.trans_le hx) hw,
    shift_line χ hg hpos hC hc hc' hx hw, smul_add, smul_smul, Perron.kernel_at_one hw]
  have hp : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by
    field_simp [Real.pi_pos.ne']
  rw [hp, one_smul, add_comm]
  rfl

end
end GRHPillars
