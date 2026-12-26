module

public import GRHDeepExt.MertensPowerSum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open Real Filter GRHPillars GRHDeep
open scoped Classical Topology

theorem ap_mertens_first_difference_limit (hg : PrimitiveGRH) (q a b : ℕ)
    (hq : 1 ≤ q) (ha : a.Coprime q) (hb : b.Coprime q) :
    Tendsto (fun x => logWeightedPrimes q a x - logWeightedPrimes q b x) atTop
      (𝓝 (apMertensFirstConstant q a - apMertensFirstConstant q b)) := by
  simpa only [sub_sub_sub_cancel_right] using
    (ap_mertens_first_limit hg q a hq ha).sub (ap_mertens_first_limit hg q b hq hb)

/-- The correction in the product constant is a convergent nonnegative series. -/
theorem ap_mertens_correction (q a : ℕ) :
    HasSum (fun p : ℕ => if p.Prime ∧ p % q = a % q then
      log ((1 - (p:ℝ)⁻¹)⁻¹) - (p:ℝ)⁻¹ else 0) (Mertens.excessLimit q a) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun p => ?_) _).mpr ?_
  · split
    · rename_i hp
      rw [log_inv]
      linarith only [log_le_sub_one_of_pos (Mertens.factor_pos hp.1)]
    exact le_rfl
  have h : Tendsto (Mertens.excess q a) atTop (𝓝 (Mertens.excessLimit q a)) :=
    (Mertens.excess_cauchy q a).le_nhds_lim
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun n => ?_
  simp only [Function.comp_apply, Mertens.excess, Mertens.correction, Nat.floor_natCast,
    Finset.sum_filter, Nat.range_succ_eq_Icc_zero]

theorem ap_mertens_third_limit (hg : PrimitiveGRH) (q a : ℕ)
    (hq : 1 ≤ q) (ha : a.Coprime q) :
    Tendsto (fun x => apPrimeProduct q a x / log x ^ (1 / (q.totient:ℝ))) atTop
      (𝓝 (apMertensThirdConstant q a)) := by
  have h : Tendsto (Mertens.excess q a) atTop (𝓝 (Mertens.excessLimit q a)) :=
    (Mertens.excess_cauchy q a).le_nhds_lim
  refine ((ap_mertens_limit hg q a hq ha).add h).rexp.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [Mertens.product_eq_exp, rpow_def_of_pos (log_pos hx), mul_one_div, ← exp_sub]
  congr 1
  ring

theorem mertens_first (hg : PrimitiveGRH) (x : ℝ) (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p) - log x - apMertensFirstConstant 1 0| ≤
      5 * 10^20 * log (3*x)^2 / √x := by
  simpa only [logWeightedPrimes, primes_mod_one, Nat.totient_one, Nat.cast_one, div_one] using
    ap_mertens_first hg x 1 0 hx le_rfl (by decide)

theorem mertens_second_constant (hg : PrimitiveGRH) :
    apMertensConstant 1 0 = eulerMascheroniConstant - Mertens.excessLimit 1 0 :=
  eq_sub_of_add_eq (exp_injective (mertens_third_constant hg))

theorem mertens_second (hg : PrimitiveGRH) (x : ℝ) (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p:ℝ)⁻¹) - log (log x) - apMertensConstant 1 0| ≤
      16 * 10^18 * log (3*x) / √x := by
  simpa only [reciprocalPrimes, primes_mod_one, Nat.totient_one, Nat.cast_one, div_one] using
    ap_mertens_uniform hg x 1 0 hx le_rfl (by decide)

theorem mertens_third (hg : PrimitiveGRH) (x : ℝ) (hx : 10^44 ≤ x) :
    |(∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p:ℝ)⁻¹)⁻¹) / (exp eulerMascheroniConstant * log x) - 1| ≤
      34 * 10^18 * log (3*x) / √x := by
  rw [← mertens_third_constant hg]
  simpa only [apPrimeProduct, primes_mod_one, Nat.totient_one, Nat.cast_one, div_one, rpow_one] using
    ap_mertens_third hg x 1 0 hx le_rfl (by decide)

end
end GRHDeepExt
