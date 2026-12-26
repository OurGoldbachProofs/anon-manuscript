module

/- The passage to the half-plane uses the ordering in GRHDeep.LogLOne
   (Apache-2.0). We take a right limit at each fixed cutoff. -/
public import GRHDeepExt.IharaBlocks

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars GRHPillars.Contour Finset Filter ArithmeticFunction
open scoped Topology Classical

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

namespace Ihara

omit [NeZero q] in
theorem weighted_continuous (K : ℕ) : ContinuousAt (fun s => weighted χ s K) 1 := by
  unfold weighted
  apply tendsto_finsetSum
  intro n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hc : ContinuousAt (fun s : ℝ => weight s n) 1 :=
    continuousAt_const.rpow continuousAt_id.neg (.inl hp.ne')
  exact (Complex.continuous_ofReal.continuousAt.comp hc).tendsto.const_mul _

theorem weighted_limit {s : ℝ} (hs : 1 < s) :
    Tendsto (weighted χ s) atTop (𝓝 (-logDeriv χ.LFunction s)) := by
  have hr : 1 < (s : ℂ).re := hs
  have hS : Summable (LSeries.term (Perron.twistedCoefficient χ) s) :=
    χ.LSeriesSummable_twist_vonMangoldt hr
  rw [← Perron.LSeries_twistedCoefficient_eq χ hr]
  apply ((tendsto_add_atTop_iff_nat 1).mpr hS.hasSum.tendsto_sum_nat).congr'
  filter_upwards with K
  rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
    sum_insert (by simp), LSeries.term_zero, zero_add, zero_add]
  refine sum_congr rfl fun n _ => ?_
  rw [LSeries.term_def₀ (Perron.twistedCoefficient_zero χ), weight,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast,
    Complex.ofReal_neg, Perron.twistedCoefficient, Pi.mul_apply]

theorem right_tail (hg : PrimitiveGRH) (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s)
    {N : ℕ} (hN : 64 ≤ N) :
    ‖-logDeriv χ.LFunction s - weighted χ s N‖ ≤ budget q N := by
  apply le_of_tendsto ((weighted_limit χ hs).sub_const (weighted χ s N)).norm
  filter_upwards [eventually_ge_atTop N] with K hK
  exact finite_tail χ hg hχ hs.le hN hK

theorem boundary (hg : PrimitiveGRH) (hχ : χ ≠ 1) {N : ℕ} (hN : 64 ≤ N) :
    ‖-logDeriv χ.LFunction 1 - weighted χ 1 N‖ ≤ budget q N := by
  have ha := analytic_logDeriv χ (all_of_primitive hg)
    (show 1/2 < ((1:ℝ):ℂ).re by norm_num)
  rw [regularizedL, ite_eq_right hχ] at ha
  have hc : ContinuousAt (fun s : ℝ => logDeriv χ.LFunction s) 1 :=
    ha.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have ht := ((hc.neg.sub (weighted_continuous χ N)).norm.continuousWithinAt
    (s := Set.Ioi 1)).tendsto
  change Tendsto _ _ (𝓝 ‖-logDeriv χ.LFunction ((1:ℝ):ℂ) - weighted χ 1 N‖) at ht
  rw [Complex.ofReal_one] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  exact right_tail χ hg hχ hs hN

omit [NeZero q] in
theorem at_one (N : ℕ) :
    weighted χ 1 N = ∑ n ∈ Icc 1 N, χ n * (vonMangoldt n : ℂ) / (n:ℂ) := by
  simp only [weighted, weight, Real.rpow_neg_one, Complex.ofReal_inv,
    Complex.ofReal_natCast, div_eq_mul_inv]

end Ihara

/-- Approximation to the logarithmic derivative at the boundary, with
a sharp cutoff and one power of the conductor logarithm. -/
theorem log_deriv_one_truncation (hg : PrimitiveGRH) (hχ : χ ≠ 1)
    (N : ℕ) (hN : 64 ≤ N) :
    ‖-(deriv χ.LFunction 1 / χ.LFunction 1) -
      ∑ n ∈ Icc 1 N, χ n * (vonMangoldt n : ℂ) / (n:ℂ)‖ ≤
      2 * 10^17 * Real.log (3 * (q:ℝ) * N) * Real.log (3 * (N:ℝ)) / Real.sqrt N := by
  rw [← Ihara.at_one]
  exact Ihara.boundary χ hg hχ hN

end
end GRHDeepExt
