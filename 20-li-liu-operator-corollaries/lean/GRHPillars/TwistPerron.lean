module

/- Adapted from the Möbius Perron argument in GRHClassical (Apache-2.0).
   The integrand now uses the holomorphic reciprocal for every character. -/

public import GRHPillars.Mertens
public import GRHPillars.Reciprocal

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Twist
noncomputable section
open Complex Filter Set MeasureTheory Contour
open scoped Topology Interval Classical

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def coeff (n : ℕ) : ℂ := χ n * (ArithmeticFunction.moebius n : ℂ)

theorem summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (coeff χ) s :=
  χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)

variable [NeZero q]

theorem series_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (coeff χ) s = charInv χ s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [charInv_eq χ (.inr hs1), DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact eq_inv_of_mul_eq_one_right (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)

/-- At positive integral endpoints a ramp of width one reproduces exactly
the desired sum, including the endpoint. -/
theorem summatory_eq {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, coeff χ n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        charInv χ (2 + t * I) * Perron.kernel X 1 (2 + t * I)) := by
  let f := coeff χ
  have h0 : f 0 = 0 := by simp [f, coeff]
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  have hsum : Summable fun n => ‖LSeries.term f (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (summable χ (by norm_num))
  have hser (t : ℝ) : LSeries f (2 + t * I) = charInv χ (2 + t * I) :=
    series_eq χ (by norm_num)
  have h := Perron.cutoff_tsum_eq_vertical f h0 hX' (by norm_num : (0:ℝ) < 1)
    (σ := 2) (by norm_num) hsum
  simp only [ofReal_ofNat, hser] at h
  rw [← h, tsum_eq_sum (s := Finset.Icc 1 X)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Perron.cutoff_eq_one (by norm_num) (by exact_mod_cast (Finset.mem_Icc.mp hn).2),
      mul_one]
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0, h0]
    have hn' : X + 1 ≤ n := by simp only [Finset.mem_Icc] at hn; omega
    rw [Perron.cutoff_eq_zero (by norm_num) (by exact_mod_cast hn'), mul_zero]

/-- The removable value at one keeps the full shifting rectangle holomorphic. -/
theorem analytic_product (hg : PrimitiveGRH) {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (fun z => charInv χ z * Perron.kernel x 1 z) s := by
  exact (analyticAt_charInv hg χ hs).mul
    (Perron.kernel_analytic hx (by norm_num) s (show 0 < s.re by linarith))

theorem rect (hg : PrimitiveGRH) {x c T : ℝ} (hx : 0 < x)
    (hc : 1/2 < c) (hc' : c ≤ 2) (hT : 0 < T) :
    rectBoundaryIntegral (fun z => charInv χ z * Perron.kernel x 1 z) c 2 (-T) T =
      2 * (Real.pi : ℂ) * I * 0 := by
  let f := fun z => charInv χ z * Perron.kernel x 1 z
  have hf : DifferentiableOn ℂ f (Icc c 2 ×ℂ Icc (-T) T) :=
    fun z hz => (analytic_product χ hg hx (s := z) (hc.trans_le hz.1.1)).differentiableAt.differentiableWithinAt
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨c, -T⟩ : ℂ) (⟨2, T⟩ : ℂ) (by
      simpa only [uIcc_of_le hc', uIcc_of_le (by linarith : -T ≤ T)] using hf)
  simpa only [rectBoundaryIntegral, smul_eq_mul, mul_zero, f] using h

theorem product_bound {x c d C : ℝ} (hx : 0 < x) (hc : 1/2 < c)
    (hd : 0 < d) (hd' : 2*d ≤ 1) (hC : 0 < C) (t : ℝ)
    (hb : ‖charInv χ (c + t * I)‖ ≤ C * (2 + |t|)^d) :
    ‖charInv χ (c + t * I) * Perron.kernel x 1 (c + t * I)‖ ≤
      36 * C * (x+1)^(c+2*d) * Sharp.tailWeight d t := by
  let u := 1 + |t|
  let k := ‖Perron.kernel x 1 (c + t * I)‖
  have hu : 0 < u := by unfold u; positivity
  have hk : 0 ≤ k := norm_nonneg _
  have hb' : ‖charInv χ (c + t * I)‖ ≤ C * (2 * u^d) := by
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine (Real.rpow_le_rpow (by positivity) (by unfold u; linarith [abs_nonneg t] :
      2 + |t| ≤ 2 * u) hd.le).trans ?_
    rw [Real.mul_rpow (by norm_num) hu.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by linarith)) (by positivity)
  rw [norm_mul, Sharp.tailWeight, show -1-d = -(1+d) by ring, Real.rpow_neg hu.le,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change ‖charInv χ (c + t * I)‖ * k * u^(1+d) ≤ _
  calc
    _ ≤ C * (2 * u^d) * k * u^(1+d) := by gcongr
    _ = 2 * C * (k * u * u^(2*d)) := by
      rw [Real.rpow_add hu, Real.rpow_one, two_mul d, Real.rpow_add hu]
      ring
    _ ≤ 2 * C * (18 * (x+1)^(c+2*d)) :=
      mul_le_mul_of_nonneg_left (Mertens.kernel_decay hx hc hd hd' t) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem shift (hg : PrimitiveGRH) {x c d M : ℝ} (hx : 0 < x) (hc : 1/2 < c)
    (hc' : c ≤ 2) (hd : 0 < d)
    (hf : ∀ σ ∈ Icc c 2, ∀ t : ℝ,
      ‖charInv χ (σ + t * I) * Perron.kernel x 1 (σ + t * I)‖ ≤ M * Sharp.tailWeight d t) :
    (∫ t : ℝ, charInv χ (2 + t * I) * Perron.kernel x 1 (2 + t * I)) =
      (∫ t : ℝ, charInv χ (c + t * I) * Perron.kernel x 1 (c + t * I)) := by
  let f := fun z => charInv χ z * Perron.kernel x 1 z
  let side := fun t : ℝ => ∫ σ in c..2, f (σ + t * I)
  have hi (σ : ℝ) (hσ : σ ∈ Icc c 2) : Integrable (fun t : ℝ => f (σ + t * I)) := by
    have hcont : Continuous (fun t : ℝ => f (σ + t * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have h := analytic_product χ hg hx (s := σ + t * I) (by simpa using hc.trans_le hσ.1)
      exact h.continuousAt.comp (f := fun v : ℝ => (σ : ℂ) + v * I) (by fun_prop)
    exact ((Sharp.tail_integrable hd).const_mul M).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall (hf σ hσ))
  have hp : Tendsto side atTop (𝓝 0) :=
    Mertens.side_limit (f := f) hc' hd hf (fun t => t)
      (tendsto_atTop_mono (fun t => le_abs_self t) tendsto_id)
  have hm : Tendsto (fun t => side (-t)) atTop (𝓝 0) := by
    apply Mertens.side_limit (f := f) hc' hd hf (fun t => -t)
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
      (right_vertical_integral_of_rect (rect χ hg hx hc hc' hT)).symm
  simpa only [add_zero, ofReal_ofNat, f] using heq

/-- The power of x in the shifted integral splits into the position of
the contour and twice the permissible growth exponent. -/
theorem summatory_bound (hg : PrimitiveGRH) {c d C : ℝ} (hc : 1/2 < c)
    (hc' : c ≤ 2) (hd : 0 < d) (hd' : 2*d ≤ 1) (hC : 0 < C)
    (hB : ∀ s : ℂ, c ≤ s.re → s.re ≤ 2 → ‖charInv χ s‖ ≤ C * (2 + |s.im|)^d)
    {X : ℕ} (hX : 1 ≤ X) :
    ‖∑ n ∈ Finset.Icc 1 X, coeff χ n‖ ≤
      (1 / (2 * Real.pi)) * (36 * C * ((X : ℝ)+1)^(c+2*d) * (2/d)) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hprod (σ : ℝ) (hσ : σ ∈ Icc c 2) (t : ℝ) :
      ‖charInv χ (σ + t * I) * Perron.kernel X 1 (σ + t * I)‖ ≤
        36 * C * ((X : ℝ)+1)^(σ+2*d) * Sharp.tailWeight d t := by
    apply product_bound χ hx (hc.trans_le hσ.1) hd hd' hC
    simpa using hB (σ + t * I) (by simpa using hσ.1) (by simpa using hσ.2)
  let M := 36 * C * ((X : ℝ)+1)^((2:ℝ)+2*d)
  have hU (σ : ℝ) (hσ : σ ∈ Icc c 2) (t : ℝ) :
      ‖charInv χ (σ + t * I) * Perron.kernel X 1 (σ + t * I)‖ ≤ M * Sharp.tailWeight d t := by
    refine (hprod σ hσ t).trans (mul_le_mul_of_nonneg_right ?_
      (by unfold Sharp.tailWeight; positivity))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left hx.le) (add_le_add_left hσ.2 _)) (by positivity)
  have hw := (Sharp.tail_integrable hd).const_mul (36 * C * ((X : ℝ)+1)^(c+2*d))
  have hi := norm_integral_le_of_norm_le hw (Eventually.of_forall (hprod c (left_mem_Icc.mpr hc')))
  rw [integral_const_mul, Sharp.tail_mass hd] at hi
  rw [summatory_eq χ hX, shift χ hg hx hc hc' hd hU,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

end
end GRHPillars.Twist
