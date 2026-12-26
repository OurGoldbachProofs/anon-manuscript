module

public import GRHDeepExt.MertensGamma
public import GRHDeepExt.MertensFirst
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
namespace Mertens
noncomputable section
open Real Filter MeasureTheory GRHPillars GRHDeep
open ArithmeticFunction hiding log
open scoped Topology Classical


variable {x : ℝ}

/-- Differentiation of the regularized real logarithm at the pole. -/
lemma limit_integral (hg : PrimitiveGRH) :
    (∫ t in Set.Ioi 1, remainder t * t⁻¹) = eulerMascheroniConstant := by
  have hder : HasDerivAt (fun s : ℝ => log (riemannZeta₁ s).re) eulerMascheroniConstant 1 := by
    have hd := (differentiable_riemannZeta₁ (↑(1:ℝ))).hasDerivAt.real_of_complex
    simpa using hd.log (by simp)
  have hh : Tendsto (fun s : ℝ => ∫ t in Set.Ioi 1, remainder t * t^(-s))
      (𝓝[>] 1) (𝓝 eulerMascheroniConstant) := by
    refine (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 : 1 < s := hs
    have he := zeta_decomposition hg h1
    rw [log_riemannZeta_eq_neg_log_sub_add_ofReal h1, productLog,
      mertens_third_constant hg, log_exp, transformed] at he
    rw [slope_def_field, div_eq_iff (by linarith)]
    simp only [Complex.ofReal_one, riemannZeta₁_one, Complex.one_re, log_one]
    linarith only [he]
  refine tendsto_nhds_unique ?_ hh
  refine tendsto_integral_filter_of_dominated_convergence majorant ?_ ?_ majorant_int ?_
  · exact Eventually.of_forall fun s =>
      (measurable_remainder.mul (show Measurable (fun t : ℝ => t^(-s)) by
        fun_prop)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using domination hg (Set.mem_Ioi.mp hs).le ht
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [← rpow_neg_one t]
  exact ((show Continuous (fun s : ℝ => remainder t * t^(-s)) by fun_prop).tendsto 1).mono_left
    nhdsWithin_le_nhds

lemma remainder_int (hg : PrimitiveGRH) :
    IntegrableOn (fun t => remainder t * t⁻¹) (Set.Ioi 1) := by
  refine Integrable.mono' majorant_int (measurable_remainder.mul measurable_inv).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [Real.rpow_neg_one] using domination hg le_rfl ht

lemma integrated (hg : PrimitiveGRH) (hx : 2 ≤ x) :
    (∫ t in 1..x, t⁻¹ * powerSum t) = (∫ t in 1..x, remainder t * t⁻¹) +
       (log x * log (log x) - log x) + productLog * log x := by
  have hx1 : 1 ≤ x := by linarith
  have hu : 0 ∉ Set.uIcc 1 x := by
    rw [Set.uIcc_of_le hx1]
    exact fun h => (by linarith [h.1])
  have hc : ContinuousOn log (Set.uIcc 1 x) :=
    fun t ht => (continuousAt_log (by rintro rfl; contradiction)).continuousWithinAt
  have hd : ∀ t ∈ Set.Ioo (min 1 x) (max 1 x), HasDerivAt log t⁻¹ t := by
    rw [min_eq_left hx1]
    exact fun t ht => hasDerivAt_log (by linarith [ht.1])
  have hn : ∀ t ∈ Set.Ioo (min 1 x) (max 1 x), 0 ≤ t⁻¹ := by
    rw [min_eq_left hx1]
    exact fun _ ht => inv_nonneg.mpr (by linarith [ht.1])
  have hi : IntervalIntegrable (fun t => remainder t * t⁻¹) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx1).mpr
      ((remainder_int hg).mono_set Set.Ioc_subset_Ioi_self)
  have hj : IntervalIntegrable (fun t => (log ∘ log) t * t⁻¹) volume 1 x :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hc hd hn).mpr
      intervalIntegral.intervalIntegrable_log'
  have hk : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 x :=
    ContinuousOn.intervalIntegrable fun t ht =>
      (continuousAt_inv₀ (by rintro rfl; contradiction)).continuousWithinAt
  have he (t : ℝ) : t⁻¹ * powerSum t = remainder t * t⁻¹ +
      (log ∘ log) t * t⁻¹ + productLog * t⁻¹ := by
    simp only [remainder, Function.comp_apply]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (hi.add hj) (hk.const_mul productLog),
    intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul, integral_inv hu,
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hc hd hn, log_one, div_one,
    integral_log_from_zero]

def coeff (n : ℕ) : ℝ := vonMangoldt n / (n * log n)

lemma coeff_sum (x : ℝ) : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, coeff n = powerSum x := by
  unfold powerSum coeff
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by decide) le_rfl) ?_
  intro n hn hn'
  have : n < 2 := lt_of_not_ge fun h => hn' (Finset.mem_Icc.mpr ⟨h,(Finset.mem_Icc.mp hn).2⟩)
  interval_cases n <;> simp

lemma mangoldt_abel (hg : PrimitiveGRH) (hx : 2 ≤ x) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, vonMangoldt n / n) - log x =
      log x * remainder x - ∫ t in 1..x, remainder t * t⁻¹ := by
  have hi : IntegrableOn (deriv log) (Set.Icc 1 x) := by
    rw [show deriv log = fun t : ℝ => t⁻¹ by ext; exact deriv_log _]
    exact ContinuousOn.integrableOn_Icc (fun _ ht =>
      (continuousAt_inv₀ (by linarith [ht.1])).continuousWithinAt)
  have he (n : ℕ) : log n * coeff n = vonMangoldt n / n := by
    rcases lt_or_ge n 2 with hn|hn
    · interval_cases n <;> simp [coeff]
    have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
    unfold coeff
    field_simp
  have ha := sum_mul_eq_sub_integral_mul₀ coeff (f := log) (by simp [coeff]) x
    (fun _ ht => differentiableAt_log (by linarith [ht.1])) hi
  simp_rw [coeff_sum, he, deriv_log] at ha
  rw [← intervalIntegral.integral_of_le (by linarith : 1 ≤ x), integrated hg hx] at ha
  rw [ha, remainder]
  ring

lemma square_log_rate (c : ℝ) :
    Tendsto (fun x => c * log (3*x)^2 / √x) atTop (𝓝 0) := by
  have h : Tendsto (fun x => log x ^ 2 / √x) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow, rpow_two] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have h3 : Tendsto (fun x : ℝ => 3*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have he := (h.comp h3).const_mul (c * √3)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  dsimp only [Function.comp_apply]
  rw [sqrt_mul (by norm_num)]
  field_simp

lemma remainder_edge (hg : PrimitiveGRH) :
    Tendsto (fun x => log x * remainder x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (square_log_rate (2 * 10^19))
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx0 : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hl]
  refine (mul_le_mul (log_le_log hx0 (by linarith : x ≤ 3*x)) (remainder_bound hg hx)
    (abs_nonneg _) (by apply log_nonneg; linarith)).trans_eq ?_
  ring

end
end Mertens

noncomputable section
open Real Filter GRHPillars GRHDeep Mertens MeasureTheory
open ArithmeticFunction hiding log
open scoped Topology Classical

theorem ap_mertens_first_limit (hg : PrimitiveGRH) (q a : ℕ) (hq : 1 ≤ q)
    (ha : a.Coprime q) :
    Tendsto (fun x => logWeightedPrimes q a x - log x / q.totient) atTop
      (𝓝 (apMertensFirstConstant q a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (square_log_rate (5 * 10^20))
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [Real.norm_eq_abs]
  exact ap_mertens_first hg x q a hx hq ha

theorem mertens_vonMangoldt_limit (hg : PrimitiveGRH) :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, vonMangoldt n / n) - log x)
      atTop (𝓝 (-eulerMascheroniConstant)) := by
  have hi := intervalIntegral_tendsto_integral_Ioi 1 (remainder_int hg) tendsto_id
  rw [limit_integral hg] at hi
  have he := (remainder_edge hg).sub hi
  rw [zero_sub] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx using (mangoldt_abel hg hx).symm

def higherPowerTerm (n : ℕ) : ℝ :=
  if n.Prime then 0 else vonMangoldt n / n

theorem mertens_first_powers (hg : PrimitiveGRH) :
    HasSum higherPowerTerm (-eulerMascheroniConstant - apMertensFirstConstant 1 0) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr ?_
  · unfold higherPowerTerm
    split
    · exact le_rfl
    exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have h := ((mertens_vonMangoldt_limit hg).sub
    (ap_mertens_first_limit hg 1 0 le_rfl (by decide))).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Nat.floor_natCast, Nat.totient_one, Nat.cast_one, div_one,
    sub_sub_sub_cancel_right, logWeightedPrimes, Nat.range_succ_eq_Icc_zero, Finset.sum_filter,
    Nat.mod_one, and_true, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · simp [hp, higherPowerTerm, vonMangoldt_apply_prime hp]
  simp [hp, higherPowerTerm]

/-- The correction is supported precisely on higher powers of primes. -/
theorem mertens_first_constant (hg : PrimitiveGRH) :
    apMertensFirstConstant 1 0 = -eulerMascheroniConstant - ∑' n, higherPowerTerm n := by
  rw [(mertens_first_powers hg).tsum_eq]
  ring

end
end GRHDeepExt
