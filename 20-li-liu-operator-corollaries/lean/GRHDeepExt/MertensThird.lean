module

public import GRHDeep.APMertens

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open Finset Real Filter GRHPillars GRHDeep
open scoped Topology Classical

theorem primes_mod_one (n : ℕ) :
    {p ∈ Finset.Icc 0 n | p.Prime ∧ p % 1 = 0 % 1} = Nat.primesLE n := by
  ext p
  simp [Nat.mem_primesLE, Nat.mod_one]

def apPrimeProduct (q a : ℕ) (x : ℝ) : ℝ :=
  ∏ p ∈ Icc 0 ⌊x⌋₊ with p.Prime ∧ p % q = a % q, (1 - (p:ℝ)⁻¹)⁻¹

namespace Mertens

def correction (p : ℕ) : ℝ := log ((1 - (p:ℝ)⁻¹)⁻¹) - (p:ℝ)⁻¹

def excess (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊ with p.Prime ∧ p % q = a % q, correction p

lemma factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p:ℝ)⁻¹ := by
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

lemma correction_bound {p : ℕ} (hp : p.Prime) :
    |correction p| ≤ 2 * ((p:ℝ)^2)⁻¹ := by
  have h := factor_pos hp
  have hs : (p:ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
  unfold correction
  apply abs_le.mpr
  constructor
  · rw [log_inv]
    linarith only [log_le_sub_one_of_pos h, show 0 ≤ ((p:ℝ)^2)⁻¹ by positivity]
  have ha := log_le_sub_one_of_pos (inv_pos.mpr h)
  refine (sub_le_sub ha le_rfl).trans ?_
  rw [← inv_pow, sub_le_iff_le_add, sub_le_iff_le_add, ← one_div, div_le_iff₀ h]
  nlinarith only [mul_nonneg (sq_nonneg (p:ℝ)⁻¹) (sub_nonneg.mpr hs)]

theorem product_eq_exp (q a : ℕ) (x : ℝ) :
    apPrimeProduct q a x = exp (reciprocalPrimes q a x + excess q a x) := by
  unfold apPrimeProduct reciprocalPrimes excess
  rw [← sum_add_distrib, exp_sum]
  refine prod_congr rfl fun p hp => ?_
  rw [correction, add_sub_cancel, exp_log (inv_pos.mpr (factor_pos (mem_filter.mp hp).2.1))]

variable {x y : ℝ}

theorem excess_diff (q a : ℕ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    |excess q a y - excess q a x| ≤ 4 / x := by
  let s (t : ℝ) := {p ∈ Icc 0 ⌊t⌋₊ | p.Prime ∧ p % q = a % q}
  have hs : s x ⊆ s y := filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.floor_mono hxy))
  have he : excess q a y - excess q a x = ∑ p ∈ s y \ s x, correction p :=
    sub_eq_iff_eq_add.mpr (sum_sdiff hs).symm
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ s y \ s x, 2 * ((p:ℝ)^2)⁻¹ := sum_le_sum fun p hp =>
      correction_bound (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
    _ ≤ ∑ p ∈ Ioo ⌊x⌋₊ (⌊y⌋₊ + 1), 2 * ((p:ℝ)^2)⁻¹ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hp,ha⟩ := mem_filter.mp hp
      exact mem_Ioo.mpr ⟨lt_of_not_ge fun h => hn (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.zero_le _,h⟩,ha⟩),Nat.lt_succ_of_le (mem_Icc.mp hp).2⟩
    _ ≤ 2 * (2 / (⌊x⌋₊ + 1:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) (by norm_num)
    _ ≤ _ := by
      rw [← mul_div_assoc, show (2:ℝ)*2 = 4 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.lt_floor_add_one x).le

theorem excess_cauchy (q a : ℕ) : Cauchy (Filter.map (excess q a) atTop) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  have ht : Tendsto (fun x : ℝ => 4 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have small {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hs : 4 / x < ε) :
      dist (excess q a y) (excess q a x) < ε := by
    rw [Real.dist_eq]
    exact (excess_diff q a hx hxy).trans_lt hs
  refine ⟨excess q a '' {x | 2 ≤ x ∧ 4 / x < ε},
    image_mem_map ((eventually_ge_atTop 2).and (ht.eventually_lt_const hε)), ?_⟩
  rintro _ ⟨x, ⟨hx, hs⟩, rfl⟩ _ ⟨y, ⟨hy, ht'⟩, rfl⟩
  rcases le_total y x with h|h
  · exact small hy h ht'
  rw [dist_comm]
  exact small hx h hs

def excessLimit (q a : ℕ) : ℝ := limUnder atTop (excess q a)

lemma excess_bound (q a : ℕ) (hx : 2 ≤ x) :
    |excess q a x - excessLimit q a| ≤ 4 / x := by
  have h : Tendsto (excess q a) atTop (𝓝 (excessLimit q a)) :=
    (excess_cauchy q a).le_nhds_lim
  rw [abs_sub_comm]
  refine le_of_tendsto ((h.sub_const (excess q a x)).abs) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact excess_diff q a hx hy

lemma small_log_error (hx : 10^44 ≤ x) :
    17 * 10^18 * log (3*x) / √x ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hr : 10^22 ≤ √x := (le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hlog : log (3*x) = log 3 + log (10^44) + 2 * log (√x / 10^22) := by
    rw [log_mul (by norm_num) hx0.ne', log_div (by positivity) (by norm_num),
      log_sqrt hx0.le, log_pow, log_pow]
    norm_num
    ring
  rw [hlog, log_pow, div_le_iff₀ (sqrt_pos.mpr hx0)]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10), hr,
    log_le_sub_one_of_pos (show 0 < √x / 10^22 by positivity)]

end Mertens

open Mertens

def apMertensThirdConstant (q a : ℕ) : ℝ :=
  exp (apMertensConstant q a + excessLimit q a)

theorem ap_mertens_third_pos (q a : ℕ) : 0 < apMertensThirdConstant q a := exp_pos _

theorem ap_mertens_log_third (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ)
    (hx : 2 ≤ x) (hq : 1 ≤ q) (ha : a.Coprime q) :
    |log (apPrimeProduct q a x) - log (log x) / q.totient - log (apMertensThirdConstant q a)| ≤
      17 * 10^18 * log (3*x) / √x := by
  rw [product_eq_exp, log_exp, apMertensThirdConstant, log_exp]
  have he := abs_add_le (reciprocalPrimes q a x - log (log x) / q.totient - apMertensConstant q a)
    (excess q a x - excessLimit q a)
  have hx1 : 1 ≤ x := by linarith
  have hr : 0 < √x := sqrt_pos.mpr (by linarith)
  have hb : 4 / x ≤ 10^18 * log (3*x) / √x := by
    refine (div_le_div_of_nonneg_left (by norm_num) hr ((Real.sqrt_le_left (by linarith : 0 ≤ x)).mpr (by nlinarith))).trans ?_
    exact div_le_div_of_nonneg_right
      (by linarith only [GRHApplications.Linnik.one_le_log_three_mul hx1]) hr.le
  convert he.trans (add_le_add (ap_mertens_uniform hg x q a hx hq ha)
    ((excess_bound q a hx).trans hb)) using 2 <;> ring

theorem ap_mertens_third (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ)
    (hx : 10^44 ≤ x) (hq : 1 ≤ q) (ha : a.Coprime q) :
    |apPrimeProduct q a x / (apMertensThirdConstant q a * log x ^ (1 / (q.totient:ℝ))) - 1| ≤
      34 * 10^18 * log (3*x) / √x := by
  have h := ap_mertens_log_third hg x q a (by linarith) hq ha
  have hl : 0 < log x := log_pos (by linarith)
  have hp : 0 < apPrimeProduct q a x := (product_eq_exp q a x).symm ▸ exp_pos _
  have he := (abs_exp_sub_one_le (h.trans (small_log_error hx))).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [exp_sub, exp_sub, exp_log hp, exp_log (ap_mertens_third_pos q a)] at he
  rw [rpow_def_of_pos hl, mul_one_div]
  convert he using 2 <;> ring

end
end GRHDeepExt
