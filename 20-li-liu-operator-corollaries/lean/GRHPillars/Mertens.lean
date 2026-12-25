module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.Statements
public import GRHPillars.CoVertical
public import GRHPillars.CoRectangle
public import GRHPillars.Spectrum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Complex Filter Set MeasureTheory Contour
open scoped Topology Interval Classical

namespace Mertens

/-- On the line of absolute convergence the regularized reciprocal is the
Dirichlet series of Möbius. -/
theorem series_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = reciprocal s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  rw [reciprocal, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  refine (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hs1)
    (riemannZeta_ne_zero_of_one_lt_re hs))).mpr ?_
  rw [mul_comm, mul_assoc, h, mul_one]

/-- At positive integral endpoints a ramp of width one reproduces exactly
the desired sum, including the endpoint. -/
theorem summatory_eq {X : ℕ} (hX : 1 ≤ X) :
    (((∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)) : ℝ) : ℂ) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        reciprocal (2 + t * I) * Perron.kernel X 1 (2 + t * I)) := by
  let f := fun n => (ArithmeticFunction.moebius n : ℂ)
  have h0 : f 0 = 0 := by simp [f]
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  have hsum : Summable fun n => ‖LSeries.term f (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num))
  have hser (t : ℝ) : LSeries f (2 + t * I) = reciprocal (2 + t * I) :=
    series_eq (by norm_num)
  have h := Perron.cutoff_tsum_eq_vertical f h0 hX' (by norm_num : (0:ℝ) < 1)
    (σ := 2) (by norm_num) hsum
  simp only [ofReal_ofNat, hser] at h
  rw [← h, tsum_eq_sum (s := Finset.Icc 1 X), Complex.ofReal_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Perron.cutoff_eq_one (by norm_num) (by exact_mod_cast (Finset.mem_Icc.mp hn).2),
      mul_one, ofReal_intCast]
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0, h0]
    have hn' : X + 1 ≤ n := by simp only [Finset.mem_Icc] at hn; omega
    rw [Perron.cutoff_eq_zero (by norm_num) (by exact_mod_cast hn'), mul_zero]

/-- The removable value at one keeps the full shifting rectangle holomorphic. -/
theorem analytic_product (hg : PrimitiveGRH) {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (fun z => reciprocal z * Perron.kernel x 1 z) s := by
  have ha := analytic_regularizedL (1 : DirichletCharacter ℂ 1) s (mem_univ _)
  have hn := regularizedL_ne (1 : DirichletCharacter ℂ 1) (all_of_primitive hg) hs
  simp only [regularizedL, ite_true] at ha hn
  have htop : AnalyticAt ℂ (fun z : ℂ => z - 1) s := analyticAt_id.sub analyticAt_const
  exact (htop.div ha hn).mul (Perron.kernel_analytic hx (by norm_num) s
    (show 0 < s.re by linarith))

theorem rect (hg : PrimitiveGRH) {x c T : ℝ} (hx : 0 < x)
    (hc : 1/2 < c) (hc' : c ≤ 2) (hT : 0 < T) :
    rectBoundaryIntegral (fun z => reciprocal z * Perron.kernel x 1 z) c 2 (-T) T =
      2 * (Real.pi : ℂ) * I * 0 := by
  let f := fun z => reciprocal z * Perron.kernel x 1 z
  have hf : DifferentiableOn ℂ f (Icc c 2 ×ℂ Icc (-T) T) :=
    fun z hz => (analytic_product hg hx (s := z) (hc.trans_le hz.1.1)).differentiableAt.differentiableWithinAt
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨c, -T⟩ : ℂ) (⟨2, T⟩ : ℂ) (by
      simpa only [uIcc_of_le hc', uIcc_of_le (by linarith : -T ≤ T)] using hf)
  simpa only [rectBoundaryIntegral, smul_eq_mul, mul_zero, f] using h

/-- Interpolating the two kernel bounds at height x+1 exchanges a small power
of the endpoint for extra decay in the vertical variable. -/
theorem kernel_decay {x c d : ℝ} (hx : 0 < x) (hc : 1/2 < c)
    (hd : 0 < d) (hd' : 2*d ≤ 1) (t : ℝ) :
    ‖Perron.kernel x 1 (c + t * I)‖ * (1+|t|) * (1+|t|)^(2*d) ≤
      18 * (x+1)^(c+2*d) := by
  let z : ℂ := c + t * I
  let u := 1 + |t|
  let k := ‖Perron.kernel x 1 z‖
  have hu : 0 < u := by unfold u; positivity
  have hk : 0 ≤ k := norm_nonneg _
  have hz : z.re = c := by simp [z]
  have hi : z.im = t := by simp [z]
  have hden : u ≤ 3*‖z‖ := by
    have hl := re_le_norm z
    have hr := abs_im_le_norm z
    rw [hz] at hl
    rw [hi] at hr
    unfold u
    linarith
  change k * u * u^(2*d) ≤ _
  rw [Real.rpow_add (by positivity : 0 < x+1), ← mul_assoc]
  by_cases hv : u ≤ x+1
  · have hb : k * ‖z‖ ≤ (x+1)^c := by
      have h := Perron.norm_kernel_le hx (by norm_num : (0:ℝ) < 1)
        (show 0 < z.re by linarith)
      rw [hz] at h
      exact (le_div_iff₀ (by linarith : 0 < ‖z‖)).mp h
    have ha : k*u ≤ 18 * (x+1)^c :=
      (mul_le_mul_of_nonneg_left hden hk).trans (by linarith [mul_nonneg hk (norm_nonneg z)])
    exact mul_le_mul ha (Real.rpow_le_rpow hu.le hv (by positivity)) (by positivity) (by positivity)
  · have hw := kernel_quadratic hx (by norm_num : (0:ℝ) < 1) hc t
    rw [div_one] at hw
    have hw' : k * u^2 ≤ 9 * ((x+1)^(c+1) + x^(c+1)) :=
      (le_div_iff₀ (by positivity : 0 < u^2)).mp hw
    have hb : k * u^2 ≤ 18 * (x+1)^c * (x+1) := by
      have he := Real.rpow_le_rpow hx.le (by linarith : x ≤ x + 1) (by linarith : 0 ≤ c+1)
      rw [Real.rpow_add_one (by positivity : x+1 ≠ 0)] at hw' he
      linarith
    have hv' : 1 ≤ u/(x+1) := (one_le_div (by positivity)).mpr (le_of_not_ge hv)
    have hp : u^(2*d) ≤ (x+1)^(2*d) * (u/(x+1)) := by
      have he := Real.rpow_le_self_of_one_le hv' hd'
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he
        (by positivity : 0 ≤ (x+1)^(2*d)))
      rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_cancel₀ _ (by positivity)]
    calc
      _ ≤ k * u * ((x+1)^(2*d) * (u/(x+1))) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (k * u^2 / (x+1)) * (x+1)^(2*d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hb) (by positivity)

theorem product_bound {x c d C : ℝ} (hx : 0 < x) (hc : 1/2 < c)
    (hd : 0 < d) (hd' : 2*d ≤ 1) (hC : 0 < C) (t : ℝ)
    (hb : ‖reciprocal (c + t * I)‖ ≤ C * (2 + |t|)^d) :
    ‖reciprocal (c + t * I) * Perron.kernel x 1 (c + t * I)‖ ≤
      36 * C * (x+1)^(c+2*d) * Sharp.tailWeight d t := by
  let u := 1 + |t|
  let k := ‖Perron.kernel x 1 (c + t * I)‖
  have hu : 0 < u := by unfold u; positivity
  have hk : 0 ≤ k := norm_nonneg _
  have hb' : ‖reciprocal (c + t * I)‖ ≤ C * (2 * u^d) := by
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine (Real.rpow_le_rpow (by positivity) (by unfold u; linarith [abs_nonneg t] :
      2 + |t| ≤ 2 * u) hd.le).trans ?_
    rw [Real.mul_rpow (by norm_num) hu.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by linarith)) (by positivity)
  rw [norm_mul, Sharp.tailWeight, show -1-d = -(1+d) by ring, Real.rpow_neg hu.le,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change ‖reciprocal (c + t * I)‖ * k * u^(1+d) ≤ _
  calc
    _ ≤ C * (2 * u^d) * k * u^(1+d) := by gcongr
    _ = 2 * C * (k * u * u^(2*d)) := by
      rw [Real.rpow_add hu, Real.rpow_one, two_mul d, Real.rpow_add hu]
      ring
    _ ≤ 2 * C * (18 * (x+1)^(c+2*d)) :=
      mul_le_mul_of_nonneg_left (kernel_decay hx hc hd hd' t) (by positivity)
    _ = _ := by ring

/-- Both horizontal edges vanish by the same integrable power envelope as the
two vertical lines. -/
theorem side_limit {f : ℂ → ℂ} {M c d : ℝ} (hc : c ≤ 2) (hd : 0 < d)
    (hf : ∀ σ ∈ Icc c 2, ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ M * Sharp.tailWeight d t)
    (u : ℝ → ℝ) (hu : Tendsto (fun t => |u t|) atTop atTop) :
    Tendsto (fun t => ∫ σ in c..2, f (σ + u t * I)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun t => 1 + |u t|) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left zero_le_one) hu
  have hw : Tendsto (fun t => Sharp.tailWeight d (u t)) atTop (𝓝 0) := by
    unfold Sharp.tailWeight
    rw [show -1-d = -(1+d) by ring]
    exact (tendsto_rpow_neg_atTop (by positivity : 0 < 1+d)).comp hshift
  have hlim : Tendsto (fun t => M * Sharp.tailWeight d (u t) * |2-c|) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hw.const_mul M).mul_const |2-c|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards with t
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro σ hσ
  rw [uIoc_of_le hc] at hσ
  exact hf σ ⟨hσ.1.le, hσ.2⟩ (u t)

set_option maxHeartbeats 1000000 in
theorem shift (hg : PrimitiveGRH) {x c d M : ℝ} (hx : 0 < x) (hc : 1/2 < c)
    (hc' : c ≤ 2) (hd : 0 < d)
    (hf : ∀ σ ∈ Icc c 2, ∀ t : ℝ,
      ‖reciprocal (σ + t * I) * Perron.kernel x 1 (σ + t * I)‖ ≤ M * Sharp.tailWeight d t) :
    (∫ t : ℝ, reciprocal (2 + t * I) * Perron.kernel x 1 (2 + t * I)) =
      (∫ t : ℝ, reciprocal (c + t * I) * Perron.kernel x 1 (c + t * I)) := by
  let f := fun z => reciprocal z * Perron.kernel x 1 z
  let side := fun t : ℝ => ∫ σ in c..2, f (σ + t * I)
  have hi (σ : ℝ) (hσ : σ ∈ Icc c 2) : Integrable (fun t : ℝ => f (σ + t * I)) := by
    have hcont : Continuous (fun t : ℝ => f (σ + t * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have h := analytic_product hg hx (s := σ + t * I) (by simpa using hc.trans_le hσ.1)
      exact h.continuousAt.comp (f := fun v : ℝ => (σ : ℂ) + v * I) (by fun_prop)
    exact ((Sharp.tail_integrable hd).const_mul M).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall (hf σ hσ))
  have hp : Tendsto side atTop (𝓝 0) :=
    side_limit (f := f) hc' hd hf (fun t => t)
      (tendsto_atTop_mono (fun t => le_abs_self t) tendsto_id)
  have hm : Tendsto (fun t => side (-t)) atTop (𝓝 0) := by
    apply side_limit (f := f) hc' hd hf (fun t => -t)
    simp only [abs_neg]
    exact tendsto_atTop_mono (fun t => le_abs_self t) tendsto_id
  have herr : Tendsto (fun t => I * (side (-t) - side t)) atTop (𝓝 0) := by
    simpa only [sub_zero, mul_zero] using (hm.sub hp).const_mul I
  have hlo : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
  have hhi : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  have hR := intervalIntegral_tendsto_integral (hi 2 (right_mem_Icc.mpr hc')) hlo hhi
  have hL := intervalIntegral_tendsto_integral (hi c (left_mem_Icc.mpr hc')) hlo hhi
  have heq : (∫ t : ℝ, f ((2:ℝ) + t * I)) = (∫ t : ℝ, f (c + t * I)) + 0 := by
    refine tendsto_nhds_unique hR ((hL.add herr).congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    simpa only [f, side, mul_zero, add_zero] using
      (right_vertical_integral_of_rect (rect hg hx hc hc' hT)).symm
  simpa only [add_zero, ofReal_ofNat, f] using heq

/-- The power of x in the shifted integral splits into the position of
the contour and twice the permissible growth exponent. -/
theorem summatory_bound (hg : PrimitiveGRH) {c d C : ℝ} (hc : 1/2 < c)
    (hc' : c ≤ 2) (hd : 0 < d) (hd' : 2*d ≤ 1) (hC : 0 < C)
    (hB : ∀ s : ℂ, c ≤ s.re → s.re ≤ 2 → ‖reciprocal s‖ ≤ C * (2 + |s.im|)^d)
    {X : ℕ} (hX : 1 ≤ X) :
    |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      (1 / (2 * Real.pi)) * (36 * C * ((X : ℝ)+1)^(c+2*d) * (2/d)) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hprod (σ : ℝ) (hσ : σ ∈ Icc c 2) (t : ℝ) :
      ‖reciprocal (σ + t * I) * Perron.kernel X 1 (σ + t * I)‖ ≤
        36 * C * ((X : ℝ)+1)^(σ+2*d) * Sharp.tailWeight d t := by
    apply product_bound hx (hc.trans_le hσ.1) hd hd' hC
    simpa using hB (σ + t * I) (by simpa using hσ.1) (by simpa using hσ.2)
  let M := 36 * C * ((X : ℝ)+1)^((2:ℝ)+2*d)
  have hU (σ : ℝ) (hσ : σ ∈ Icc c 2) (t : ℝ) :
      ‖reciprocal (σ + t * I) * Perron.kernel X 1 (σ + t * I)‖ ≤ M * Sharp.tailWeight d t := by
    refine (hprod σ hσ t).trans (mul_le_mul_of_nonneg_right ?_
      (by unfold Sharp.tailWeight; positivity))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left hx.le) (add_le_add_left hσ.2 _)) (by positivity)
  have hw := (Sharp.tail_integrable hd).const_mul (36 * C * ((X : ℝ)+1)^(c+2*d))
  have hi := norm_integral_le_of_norm_le hw (Eventually.of_forall (hprod c (left_mem_Icc.mpr hc')))
  rw [integral_const_mul, Sharp.tail_mass hd] at hi
  rw [← Real.norm_eq_abs, ← Complex.norm_real, summatory_eq hX, shift hg hx hc hc' hd hU,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

end Mertens

/-- Perron inversion for the Möbius coefficients using the reciprocal bound on
each fixed strip to the right of the critical line. -/
theorem mertens_of_littlewood (hg : PrimitiveGRH) (h : Littlewood) : MertensBound := by
  intro ε hε
  let d := min (ε/3) (1/4)
  let c := 1/2 + d
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/4 := min_le_right _ _
  have hdε : d ≤ ε/3 := min_le_left _ _
  have hc : 1/2 < c := by unfold c; linarith
  have hc' : c ≤ 3/4 := by unfold c; linarith
  obtain ⟨C, hC, hB⟩ := h c d hc hc' hd
  refine ⟨(1 / (2 * Real.pi)) * (36 * C * (2:ℝ)^(c+2*d) * (2/d)), by positivity, ?_⟩
  intro X hX
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hp : ((X : ℝ)+1)^(c+2*d) ≤ (2:ℝ)^(c+2*d) * (X : ℝ)^(1/2+ε) := by
    refine (Real.rpow_le_rpow (by positivity) (by linarith : (X : ℝ)+1 ≤ 2*X)
      (by linarith : 0 ≤ c+2*d)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (by unfold c; linarith)) (by positivity)
  refine (Mertens.summatory_bound hg hc (by linarith) hd (by linarith) hC hB hX).trans ?_
  calc
    _ ≤ (1 / (2 * Real.pi)) * (36 * C * ((2:ℝ)^(c+2*d) * (X : ℝ)^(1/2+ε)) * (2/d)) := by
      gcongr
    _ = _ := by ring

end
end GRHPillars
