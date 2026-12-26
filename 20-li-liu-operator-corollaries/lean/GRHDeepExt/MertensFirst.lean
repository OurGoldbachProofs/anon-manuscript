module

/- Abel summation and the tail majorant adapt GRHDeep.APAbel and GRHDeep.APTail
   (Apache-2.0). Here the cumulative function is the reciprocal sum. -/

public import GRHDeep.APMertens

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open Finset Real Filter MeasureTheory GRHPillars GRHDeep
open scoped Topology Classical

def logWeightedPrimes (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊ with p.Prime ∧ p % q = a % q, log p / p

namespace Mertens

def residual (q a : ℕ) (x : ℝ) : ℝ := AP.centered q a x - apMertensConstant q a

/-- Subtract the moving boundary term before taking a Cauchy limit. -/
def adjusted (q a : ℕ) (x : ℝ) : ℝ :=
  logWeightedPrimes q a x - log x / q.totient - log x * residual q a x

variable {x y : ℝ} {q a : ℕ}

def weight (q a p : ℕ) : ℝ := (p:ℝ)⁻¹ * AP.indicator q a p

lemma log_diff (q a : ℕ) (hxy : x ≤ y) :
    logWeightedPrimes q a y - logWeightedPrimes q a x =
      ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, log p * weight q a p := by
  have he : Icc 0 ⌊y⌋₊ \ Icc 0 ⌊x⌋₊ = Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext p
    simp [and_comm]
  have ha (z : ℝ) : logWeightedPrimes q a z =
      ∑ p ∈ Icc 0 ⌊z⌋₊, log p * weight q a p := by
    simp [logWeightedPrimes, sum_filter, weight, AP.indicator, div_eq_mul_inv]
  rw [ha, ha, ← he, sub_eq_iff_eq_add]
  exact (sum_sdiff (Icc_subset_Icc le_rfl (Nat.floor_mono hxy))).symm

lemma log_int (hx : 2 ≤ x) (y : ℝ) :
    IntegrableOn (deriv log) (Set.Icc x y) := by
  rw [show deriv log = fun t : ℝ => t⁻¹ by ext; exact deriv_log _]
  exact ContinuousOn.integrableOn_Icc (fun _ ht =>
    (continuousAt_inv₀ (by linarith [ht.1])).continuousWithinAt)

lemma sum_weight (q a : ℕ) (x : ℝ) :
    (∑ p ∈ Icc 0 ⌊x⌋₊, weight q a p) = reciprocalPrimes q a x :=
  (AP.reciprocal_sum q a x).symm

lemma log_abel (q a : ℕ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    logWeightedPrimes q a y - logWeightedPrimes q a x =
      log y * reciprocalPrimes q a y - log x * reciprocalPrimes q a x -
      ∫ t in x..y, deriv log t * reciprocalPrimes q a t := by
  rw [log_diff q a hxy, sum_mul_eq_sub_sub_integral_mul (weight q a) (f := log)
    (by linarith) hxy (fun _ ht => differentiableAt_log (by linarith [ht.1]))
    (log_int hx y), ← intervalIntegral.integral_of_le hxy]
  simp_rw [sum_weight]

lemma smooth_abel (hx : 2 ≤ x) (hxy : x ≤ y) :
    log y - log x = log y * log (log y) - log x * log (log x) -
      ∫ t in x..y, deriv log t * log (log t) := by
  have ht : ∀ t ∈ Set.uIcc x y, 2 ≤ t := by
    rw [Set.uIcc_of_le hxy]
    exact fun _ h => hx.trans h.1
  have hd := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr (log_int hx y)
  have hder : ∀ t ∈ Set.uIcc x y, HasDerivAt log (deriv log t) t :=
    fun t h => (differentiableAt_log (by linarith [ht t h])).hasDerivAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hder
    (fun t h => AP.loglog_deriv (ht t h)) hd
    (show IntervalIntegrable (fun t => t⁻¹ * (1 / log t)) volume x y from
      (AP.li_int hx hxy).continuousOn_mul fun t h =>
      (continuousAt_inv₀ (by linarith [ht t h])).continuousWithinAt)
  rw [← h, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hd]
  refine intervalIntegral.integral_congr fun t h => ?_
  have hl := (log_pos (show 1 < t by linarith [ht t h])).ne'
  rw [deriv_log]
  field_simp

lemma adjustment_diff (q a : ℕ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    adjusted q a y - adjusted q a x = -(∫ t in x..y, deriv log t * residual q a t) := by
  have hd := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr (log_int hx y)
  have hp := integrableOn_mul_sum_Icc (weight q a) (m := 0) (by linarith : 0 ≤ x)
    (log_int hx y)
  simp_rw [sum_weight] at hp
  have hpc := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr hp
  have hc : ContinuousOn (fun t => log (log t)) (Set.uIcc x y) := by
    rw [Set.uIcc_of_le hxy]
    exact fun _ h => (AP.loglog_deriv (hx.trans h.1)).continuousAt.continuousWithinAt
  have he : (∫ t in x..y, deriv log t * residual q a t) =
      (∫ t in x..y, deriv log t * reciprocalPrimes q a t) -
      (∫ t in x..y, deriv log t * log (log t)) / q.totient -
      (log y - log x) * apMertensConstant q a := by
    unfold residual AP.centered
    simp_rw [mul_sub, ← mul_div_assoc]
    rw [intervalIntegral.integral_sub (hpc.sub ((hd.mul_continuousOn hc).div_const _))
      (hd.mul_const _), intervalIntegral.integral_sub hpc ((hd.mul_continuousOn hc).div_const _),
      intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt _ hd]
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    exact (differentiableAt_log (by linarith [ht.1])).hasDerivAt
  rw [he]
  unfold adjusted residual AP.centered
  linear_combination log_abel q a hx hxy - (smooth_abel hx hxy) / q.totient

lemma residual_bound (hg : PrimitiveGRH) (hx : 2 ≤ x) (hq : 1 ≤ q) (ha : a.Coprime q) :
    |residual q a x| ≤ 11 * AP.edge x := by
  refine (ap_mertens_tail hg x q a hx hq ha).trans ?_
  unfold AP.edge
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [AP.half_log hx]) (sqrt_nonneg _)

lemma increment (hg : PrimitiveGRH) (hx : 2 ≤ x) (hxy : x ≤ y)
    (hq : 1 ≤ q) (ha : a.Coprime q) :
    |adjusted q a y - adjusted q a x| ≤ 11 * AP.tail x := by
  have hi := AP.tail_int hx hxy
  rw [adjustment_diff q a hx hxy, abs_neg, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hxy
    (Eventually.of_forall fun t ht => ?_) (hi.const_mul 11)).trans ?_
  · have ht0 : 0 < t := by linarith [ht.1]
    rw [Real.norm_eq_abs, deriv_log, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    refine (mul_le_mul_of_nonneg_left (residual_bound hg (hx.trans ht.1.le) hq ha)
      (by positivity)).trans_eq ?_
    unfold AP.edge AP.density
    field_simp
    rw [sq_sqrt ht0.le, mul_comm]
  have hd : ∀ t ∈ Set.uIcc x y, HasDerivAt (fun u => -AP.tail u) (AP.density t) t := by
    rw [Set.uIcc_of_le hxy]
    exact fun _ ht => AP.tail_deriv (hx.trans ht.1)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hy : 0 ≤ AP.tail y := by
    unfold AP.tail
    have := AP.half_log (hx.trans hxy)
    positivity
  linarith

lemma tail_bound (hx : 2 ≤ x) : AP.tail x ≤ 10 * AP.edge x := by
  unfold AP.tail AP.edge
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [AP.half_log hx]) (sqrt_nonneg _)

lemma cauchy (hg : PrimitiveGRH) (hq : 1 ≤ q) (ha : a.Coprime q) :
    Cauchy (Filter.map (adjusted q a) atTop) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  have ht := AP.edge_zero.eventually_lt_const (show 0 < ε / 110 by positivity)
  have small {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hs : AP.edge x < ε / 110) :
      dist (adjusted q a y) (adjusted q a x) < ε := by
    rw [Real.dist_eq]
    exact (increment hg hx hxy hq ha).trans_lt (by linarith [tail_bound hx])
  refine ⟨adjusted q a '' {x | 2 ≤ x ∧ AP.edge x < ε / 110},
    image_mem_map ((eventually_ge_atTop 2).and ht), ?_⟩
  rintro _ ⟨x, ⟨hx, hs⟩, rfl⟩ _ ⟨y, ⟨hy, ht'⟩, rfl⟩
  rcases le_total y x with h|h
  · exact small hy h ht'
  rw [dist_comm]
  exact small hx h hs

end Mertens

open Mertens

def apMertensFirstConstant (q a : ℕ) : ℝ := limUnder atTop (adjusted q a)

theorem ap_mertens_first (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ)
    (hx : 2 ≤ x) (hq : 1 ≤ q) (ha : a.Coprime q) :
    |logWeightedPrimes q a x - log x / q.totient - apMertensFirstConstant q a| ≤
      5 * 10^20 * log (3*x)^2 / √x := by
  have h : Tendsto (adjusted q a) atTop (𝓝 (apMertensFirstConstant q a)) :=
    (Mertens.cauchy hg hq ha).le_nhds_lim
  have hb : |adjusted q a x - apMertensFirstConstant q a| ≤ 11 * AP.tail x := by
    rw [abs_sub_comm]
    refine le_of_tendsto ((h.sub_const (adjusted q a x)).abs) ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    exact increment hg hx hy hq ha
  have h0 : 0 ≤ log x := by linarith [AP.half_log hx]
  refine (abs_sub_le _ (adjusted q a x) _).trans ?_
  rw [show logWeightedPrimes q a x - log x / q.totient - adjusted q a x =
       log x * residual q a x by unfold adjusted; ring, abs_mul, abs_of_nonneg h0]
  refine (add_le_add (mul_le_mul_of_nonneg_left (residual_bound hg hx hq ha) h0)
    (hb.trans (mul_le_mul_of_nonneg_left (tail_bound hx) (by norm_num)))).trans ?_
  unfold AP.edge
  simp only [← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  have hl := log_le_log (by linarith : 0 < x) (by linarith : x ≤ 3*x)
  have hu := GRHApplications.Linnik.one_le_log_three_mul (by linarith : 1 ≤ x)
  nlinarith only [h0, hl, hu]

theorem ap_mertens_first_difference (hg : PrimitiveGRH) (x : ℝ) (q a b : ℕ)
    (hx : 2 ≤ x) (hq : 1 ≤ q) (ha : a.Coprime q) (hb : b.Coprime q) :
    |logWeightedPrimes q a x - logWeightedPrimes q b x -
      (apMertensFirstConstant q a - apMertensFirstConstant q b)| ≤
        10^21 * log (3*x)^2 / √x := by
  have h := (abs_sub _ _).trans (add_le_add (ap_mertens_first hg x q a hx hq ha)
    (ap_mertens_first hg x q b hx hq hb))
  convert h using 2 <;> ring_nf

end
end GRHDeepExt
