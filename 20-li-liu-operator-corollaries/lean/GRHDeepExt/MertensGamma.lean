module

public import GRHDeepExt.MertensZeta
public import GRHDeep.LogLEuler

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open Real Filter MeasureTheory GRHPillars GRHDeep
open scoped Topology Classical

namespace Mertens

variable {x s : ℝ}

lemma primeLog_eq (x : ℝ) :
    LogL.primeLog (1 : DirichletCharacter ℂ 1) ⌊x⌋₊ =
      (log (apPrimeProduct 1 0 x) : ℂ) := by
  rw [LogL.primeLog, apPrimeProduct, primes_mod_one, log_prod (fun _ hp =>
    (inv_pos.mpr (factor_pos (Nat.mem_primesLE.mp hp).2)).ne'), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hu : (1 : DirichletCharacter ℂ 1) p = 1 :=
    congrFun (DirichletCharacter.modOne_eq_one (χ := (1 : DirichletCharacter ℂ 1))) p
  rw [hu, one_div, Complex.ofReal_log (inv_pos.mpr
    (factor_pos (Nat.mem_primesLE.mp hp).2)).le]
  push_cast
  rfl

lemma weighted_eq (x : ℝ) :
    LogL.weighted (1 : DirichletCharacter ℂ 1) 1 ⌊x⌋₊ = (powerSum x : ℂ) := by
  rw [LogL.at_one, powerSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hu : (1 : DirichletCharacter ℂ 1) n = 1 :=
    congrFun (DirichletCharacter.modOne_eq_one (χ := (1 : DirichletCharacter ℂ 1))) n
  rw [hu, one_mul]
  push_cast
  rfl

def productLog : ℝ := log (apMertensThirdConstant 1 0)

def remainder (t : ℝ) : ℝ := powerSum t - log (log t) - productLog

lemma remainder_bound (hg : PrimitiveGRH) (hx : 2 ≤ x) :
    |remainder x| ≤ 2 * 10^19 * log (3*x) / √x := by
  have hp := LogL.primeLog_error (1 : DirichletCharacter ℂ 1)
    (show 1 ≤ ⌊x⌋₊ from Nat.le_floor (by push_cast; linarith))
  rw [primeLog_eq, weighted_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm] at hp
  have h1 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (show 1 ≤ ⌊x⌋₊ from
    Nat.le_floor (by push_cast; linarith))
  have h2 : 6 / √(⌊x⌋₊:ℝ) ≤ 12 / √x := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : √x ≤ 2 * √(⌊x⌋₊:ℝ) := by
      apply (sqrt_le_left (by positivity)).mpr
      rw [mul_pow, sq_sqrt (by positivity)]
      linarith [Nat.lt_floor_add_one x]
    linarith
  have h := ap_mertens_log_third hg x 1 0 hx le_rfl (by decide)
  rw [Nat.totient_one, Nat.cast_one, div_one] at h
  have he := (abs_add_le _ _).trans (add_le_add (hp.trans h2) h)
  unfold remainder productLog
  refine le_trans (b := 12 / √x + 17 * 10^18 * log (3*x) / √x) ?_ ?_
  · convert he using 2
    ring
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [GRHApplications.Linnik.one_le_log_three_mul (by linarith : 1 ≤ x)])
    (sqrt_nonneg _)

lemma infinity_bound (hg : PrimitiveGRH) (hx : 2 ≤ x) :
    |remainder x| * x⁻¹ ≤ 12 * 10^19 * x^(-(5:ℝ)/4) := by
  have hx0 : 0 < x := by linarith
  have hl : log (3*x) ≤ 6 * x^((1:ℝ)/4) := by
    rw [log_mul (by norm_num) hx0.ne']
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
      log_le_rpow_div hx0.le (by norm_num : (0:ℝ) < 1/4),
      Real.one_le_rpow (by linarith : 1 ≤ x) (by norm_num : (0:ℝ) ≤ 1/4)]
  calc
    _ ≤ 2 * 10^19 * (6 * x^((1:ℝ)/4)) / √x * x⁻¹ := by
      exact mul_le_mul_of_nonneg_right ((remainder_bound hg hx).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num))
          (sqrt_nonneg _))) (by positivity)
    _ = _ := by
      rw [show -(5:ℝ)/4 = 1/4 - 1/2 - 1 by norm_num, rpow_sub_one hx0.ne',
        rpow_sub hx0, sqrt_eq_rpow]
      ring

/-- Near one the logarithmic singularity is integrable, and at infinity the
    cancellation leaves an integrable bound even at the endpoint s = 1. -/
def majorant (x : ℝ) :=
  12 * 10^19 * x^(-(5:ℝ)/4) + 2 * (|log (log x) * x^(-(2:ℝ))| +
    |productLog| * x^(-(2:ℝ)))

lemma majorant_int : IntegrableOn majorant (Set.Ioi 1) := by
  exact Integrable.add ((integrableOn_Ioi_rpow_of_lt
    (by norm_num : -(5:ℝ)/4 < -1) zero_lt_one).const_mul _) (Integrable.const_mul
      (Integrable.add (integrableOn_log_log_mul_rpow (by norm_num : (1:ℝ) < 2)).abs
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) zero_lt_one).const_mul _)) _)

lemma domination (hg : PrimitiveGRH) (hs : 1 ≤ s) (hx : 1 < x) :
    ‖remainder x * x^(-s)‖ ≤ majorant x := by
  have hx0 : 0 < x := by linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hk := Real.rpow_le_rpow_of_exponent_le hx.le (neg_le_neg hs)
  rw [Real.rpow_neg_one] at hk
  refine (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans ?_
  unfold majorant
  rcases le_or_gt 2 x with ht|ht
  · exact (infinity_bound hg ht).trans (le_add_of_nonneg_right (by positivity))
  have hp : powerSum x = 0 := by
    have hf : ⌊x⌋₊ < 2 := (Nat.floor_lt hx0.le).mpr (by push_cast; exact ht)
    rw [powerSum, Finset.Icc_eq_empty_of_lt hf, Finset.sum_empty]
  have h1 : |remainder x| ≤ |log (log x)| + |productLog| := by
    rw [remainder, hp, zero_sub, sub_eq_add_neg, ← neg_add, abs_neg]
    exact abs_add_le _ _
  have h2 : x⁻¹ ≤ 2 * x^(-(2:ℝ)) := by
    rw [rpow_neg hx0.le, Real.rpow_two, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hx0
      (by positivity)]
    nlinarith
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 (-(2:ℝ)))]
  exact le_add_of_nonneg_of_le (by positivity) (by ring_nf; exact le_rfl)

lemma measurable_remainder : Measurable remainder := by
  have hp : Measurable powerSum :=
    (measurable_of_countable
      (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt n / (n * log n))).comp
      measurable_id.nat_floor
  exact (hp.sub Real.measurable_log.log).sub measurable_const

def transformed (s : ℝ) : ℝ := (s-1) * ∫ t in Set.Ioi 1, remainder t * t^(-s)

lemma transformed_limit (hg : PrimitiveGRH) :
    Tendsto transformed (𝓝[>] 1) (𝓝 0) := by
  have hh : Tendsto (fun s : ℝ => (s - 1) * ∫ t in Set.Ioi 1, majorant t)
      (𝓝[>] 1) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hh.sub_const 1).mul_const
      (∫ t in Set.Ioi 1, majorant t)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [transformed, norm_mul, Real.norm_of_nonneg (sub_pos.mpr (Set.mem_Ioi.mp hs)).le]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le majorant_int
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      domination hg (Set.mem_Ioi.mp hs).le ht)) (sub_pos.mpr (Set.mem_Ioi.mp hs)).le

lemma zeta_decomposition (hg : PrimitiveGRH) (hs : 1 < s) :
    log (riemannZeta s).re + log (s-1) - transformed s = productLog - eulerMascheroniConstant := by
  have hi : IntegrableOn (fun t => remainder t * t^(-s)) (Set.Ioi 1) := by
    refine Integrable.mono' majorant_int (measurable_remainder.mul
      (show Measurable (fun t : ℝ => t^(-s)) by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using domination hg hs.le ht
  have hj := integrableOn_log_log_mul_rpow hs
  have hk := integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) zero_lt_one
  have he (t : ℝ) : powerSum t * t^(-s) =
      remainder t * t^(-s) + log (log t) * t^(-s) + productLog * t^(-s) := by
    unfold remainder
    ring
  rw [log_zeta_integral hs, transformed, eulerMascheroniConstant_eq_neg_integral_log_log hs]
  simp_rw [he]
  have hij : IntegrableOn (fun t => remainder t * t^(-s) + log (log t) * t^(-s)) (Set.Ioi 1) :=
    hi.add hj
  rw [integral_add hij (hk.const_mul productLog), integral_add hi hj, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
  have he' : (s-1) * (-1 / (-s + 1)) = 1 := by
    rw [show -s+1 = -(s-1) by ring, neg_div_neg_eq, mul_one_div, div_self (by linarith)]
  linear_combination productLog * he'

end Mertens

open Mertens

/-- Identification of the constant via the pole of zeta and the logarithmic
    integral for the derivative of Gamma at one. -/
theorem mertens_third_constant (hg : PrimitiveGRH) :
    apMertensThirdConstant 1 0 = exp eulerMascheroniConstant := by
  have hz := log_riemannZeta_add_log_sub_isLittleO_ofReal.tendsto_zero_of_tendsto
    tendsto_const_nhds
  have ht : Tendsto (fun _ : ℝ => productLog - eulerMascheroniConstant) (𝓝[>] 1)
      (𝓝 (0 - 0)) := by
    refine (hz.sub (transformed_limit hg)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using zeta_decomposition hg hs
  have he : productLog = eulerMascheroniConstant :=
    sub_eq_zero.mp (by simpa using tendsto_nhds_unique tendsto_const_nhds ht)
  rw [← he, productLog, exp_log (ap_mertens_third_pos 1 0)]

end
end GRHDeepExt
