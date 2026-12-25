module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.CoRegularized

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Contour
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology

/-- In the open right half-plane no Euler factor deleted on changing level vanishes.
Compare LiLiuMissErhSplitPairApAsymptotic.lean, lines 9–37. -/
theorem all_of_primitive (hyp : PrimitiveGRH) : GRH := by
  intro q _ χ z hz hlt hzero
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hne : z ≠ 1 := by rintro rfl; simp at hlt
  rw [← χ.changeLevel_primitiveCharacter,
    DirichletCharacter.LFunction_changeLevel _ _ (Or.inr hne)] at hzero
  apply hyp χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive z hz hlt
  refine (mul_eq_zero.mp hzero).resolve_right (Finset.prod_ne_zero_iff.mpr ?_)
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hlt' : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-z)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpr.pos, neg_re]
    exact (mul_le_of_le_one_left (by positivity) (χ.primitiveCharacter.norm_le_one p)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (neg_lt_zero.mpr hz))
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hlt'
  exact hlt'.false

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

theorem regularizedL_ne (hg : GRH) {z : ℂ} (hz : 1/2 < z.re) : regularizedL χ z ≠ 0 :=
  fun h => hz.ne' (regularizedL_zero_line χ hg (by linarith) h)

theorem analytic_logDeriv (hg : GRH) {z : ℂ} (hz : 1/2 < z.re) :
    AnalyticAt ℂ (logDeriv (regularizedL χ)) z := by
  have hf := analytic_regularizedL χ z (mem_univ _)
  exact hf.deriv.div hf (regularizedL_ne χ hg hz)

set_option maxHeartbeats 2000000 in
theorem continuous_contour (hg : GRH) {c : ℝ} (hc : 1/2 < c) (hc' : c ≤ 3/4) :
    Continuous (fun t : ℝ => contourLog χ ((c : ℂ) + t * I)) := by
  let z := fun t : ℝ => (c : ℂ) + t * I
  have hzc : Continuous z := by unfold z; fun_prop
  have hzr (t : ℝ) : (z t).re = c := by simp [z]
  apply continuous_iff_continuousAt.mpr
  intro t
  have ha := analytic_logDeriv χ hg (show 1/2 < (z t).re by rw [hzr]; exact hc)
  have hs : z t - 1 ≠ 0 := by
    intro he
    have h := congrArg re he
    rw [sub_re, one_re, zero_re, hzr] at h
    linarith
  have hDen : AnalyticAt ℂ (fun w : ℂ => w - 1) (z t) := analyticAt_id.sub analyticAt_const
  have hFlag : AnalyticAt ℂ (fun _ : ℂ => principalFlag χ) (z t) := analyticAt_const
  have hPole : AnalyticAt ℂ (fun w : ℂ => principalFlag χ / (w - 1)) (z t) :=
    hFlag.div hDen hs
  have hContour : AnalyticAt ℂ (contourLog χ) (z t) := ha.neg.add hPole
  exact hContour.continuousAt.comp (hzc.continuousAt : ContinuousAt z t)

theorem contour_bound (hg : GRH) {C : ℝ} (hC : UniformDirichletLogDerivative C)
    {c σ t : ℝ} (hc : 1/2 < c) (hσ : c ≤ σ) (hσ' : σ ≤ 2)
    (hs : 1/4 ≤ ‖(σ : ℂ) + t * I - 1‖) :
    ‖contourLog χ ((σ : ℂ) + t * I)‖ ≤
      (C + 4) * logHeight q t * (1 + (c-1/2)⁻¹) := by
  let z := (σ : ℂ) + t * I
  have hzr : z.re = σ := by simp [z]
  have hd : 0 < c - 1/2 := sub_pos.mpr hc
  have hsep (ρ : ℂ) (hρ : 0 < ρ.re) (hz : regularizedL χ ρ = 0) : c-1/2 ≤ ‖z - ρ‖ := by
    apply le_trans _ (re_le_norm _)
    rw [sub_re, hzr, regularizedL_zero_line χ hg hρ hz]
    exact sub_le_sub_right hσ _
  have hL := hC q χ σ t (c-1/2) ⟨by linarith, hσ'⟩ hd hsep
  have hflag : ‖principalFlag χ‖ ≤ 1 := by
    unfold principalFlag
    split <;> simp
  have hsmall : ‖principalFlag χ / (z - 1)‖ ≤ 4 := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hflag (norm_nonneg _)).trans
      ((one_div_le_one_div_of_le (by norm_num) hs).trans (by norm_num))
  have hlog := logHeight_ge_one q t
  have h4 : (4 : ℝ) ≤ 4 * logHeight q t * (1 + (c-1/2)⁻¹) :=
    (le_mul_of_one_le_right (by norm_num) hlog).trans
      (le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right (by positivity)))
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add hL (hsmall.trans h4)).trans_eq (by ring)

theorem contour_line_bound (hg : GRH) {C : ℝ} (hC : UniformDirichletLogDerivative C)
    {c : ℝ} (hc : 1/2 < c) (hc' : c ≤ 3/4) (t : ℝ) :
    ‖contourLog χ ((c : ℂ) + t * I)‖ ≤
      (C + 4) * logHeight q t * (1 + (c-1/2)⁻¹) := by
  apply contour_bound χ hg hC hc le_rfl (by linarith)
  rw [norm_sub_rev]
  apply le_trans _ (re_le_norm _)
  simp only [sub_re, one_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
  linarith

theorem contour_side_bound (hg : GRH) {C : ℝ} (hpos : 0 < C)
    (hC : UniformDirichletLogDerivative C) {c t : ℝ} (hc : 1/2 < c) (ht : 1 ≤ |t|)
    (σ : ℝ) (hσ : σ ∈ Icc c 2) :
    ‖contourLog χ ((σ : ℂ) + t * I)‖ ≤
      ((C + 4) * (1 + (c-1/2)⁻¹)) * logHeight q t ^ 2 := by
  have hd := sub_pos.mpr hc
  have hs : 1/4 ≤ ‖(σ : ℂ) + t * I - 1‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    simpa using (by linarith : (1:ℝ)/4 ≤ |t|)
  refine (contour_bound χ hg hC hc hσ.1 hσ.2 hs).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (logHeight_ge_one q t) (by decide)) (by positivity)

theorem contour_right (t : ℝ) : contourLog χ (2 + t * I) =
    -logDeriv (DirichletCharacter.LFunction χ) (2 + t * I) := by
  have hn : (2 : ℂ) + t * I ≠ 1 := by
    intro h
    have e := congrArg re h
    norm_num at e
  have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hn) (by norm_num)
  rw [contourLog, logDeriv_regularizedL_eq χ hn hL]
  ring

end
end GRHPillars.Contour
