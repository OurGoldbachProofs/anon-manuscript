module

public import GRHDeepExt.GoldbachRefined

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open Finset GRHPillars GRHApplications GRHDeep Filter Goldbach
open scoped Classical Topology

def pairExceptions (N : ℕ) (ε : ℝ) : Finset ℕ :=
  (evenBlock N).filter fun m =>
    ε * (singularSeries m * Weighted.pairMass N m) <
      |weightedPairs N m - singularSeries m * Weighted.pairMass N m|

theorem goldbach_main_lower {N m : ℕ} (hN : 16 ≤ N) (hm : m ∈ evenBlock N) :
    (N:ℝ)/1000 ≤ singularSeries m * Weighted.pairMass N m := by
  obtain ⟨hp,he,hw⟩ := block_data hN hm
  exact hw.trans (le_mul_of_one_le_left ((show (0:ℝ) ≤ N/1000 by positivity).trans hw)
    (singular_lower hp he))

/-- Quantitative exceptional count for every prescribed relative error. -/
theorem goldbach_relative_exceptions (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N)
    (ε : ℝ) (hε : 0 < ε) :
    ((pairExceptions N ε).card : ℝ) ≤
      (11 * 10^60 / ε^2) * Real.sqrt N * Real.log (3 * (N:ℝ))^3 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : pairExceptions N ε ⊆ evenBlock N := filter_subset _ _
  apply le_of_mul_le_mul_right _ (show 0 < (ε * (N/1000:ℝ))^2 by positivity)
  refine le_trans ?_ ((goldbach_variance hg N hN).trans_eq (by field_simp; ring))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun m hm => ?_
  rw [← sq_abs (weightedPairs N m - _)]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
    (goldbach_main_lower hN (hs hm)) hε.le).trans (mem_filter.mp hm).2.le) 2

/-- The relative tolerance can tend to zero while the exceptions are o(N). -/
theorem goldbach_asymptotic (hg : PrimitiveGRH) :
    Tendsto (fun N : ℕ => ((pairExceptions N (1 / Real.log (3 * (N:ℝ)))).card : ℝ) / N)
      atTop (𝓝 0) := by
  have h := ((Binary.scale_ratio 5).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (11 * 10^60)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ h
  filter_upwards [eventually_ge_atTop 16] with N hN
  have hL := log_scale (show 1 ≤ N by omega)
  have hl : 0 < Real.log (3 * (N:ℝ)) := by linarith
  refine (div_le_div_of_nonneg_right (goldbach_relative_exceptions hg N hN _
    (by positivity)) (Nat.cast_nonneg N)).trans_eq ?_
  simp only [Function.comp_apply, Binary.scale, one_div, inv_pow, div_inv_eq_mul]
  ring

theorem goldbach_quarter_exceptions (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N) :
    ((pairExceptions N (3/4)).card : ℝ) ≤
      2 * 10^61 * Real.sqrt N * Real.log (3 * (N:ℝ))^3 := by
  have hL := log_scale (show 1 ≤ N by omega)
  refine (goldbach_relative_exceptions hg N hN (3/4) (by norm_num)).trans ?_
  gcongr
  norm_num

theorem goldbach_quarter {N m : ℕ} (hm : m ∈ evenBlock N)
    (h : m ∉ pairExceptions N (3/4)) :
    (1/4) * singularSeries m * Weighted.pairMass N m ≤ weightedPairs N m := by
  have hu := le_of_not_gt fun hx => h (mem_filter.mpr ⟨hm,hx⟩)
  linarith only [(abs_le.mp hu).1]

/-- Ordered pairs of actual primes in the support block. -/
def primePairs (N m : ℕ) : Finset (ℕ × ℕ) :=
  ((block N) ×ˢ (block N)).filter fun z => z.1 + z.2 = m ∧ z.1.Prime ∧ z.2.Prime

theorem weightedPairs_le {N : ℕ} (hN : 16 ≤ N) (m : ℕ) :
    weightedPairs N m ≤ ((primePairs N m).card : ℝ) * Real.log (6 * (N:ℝ))^2 := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hlog := Real.log_nonneg (show 1 ≤ 6 * (N:ℝ) by linarith)
  have hw (i : ℕ) (hi : i ∈ block N) :
      0 ≤ Weighted.weight N i * Real.log i ∧
      Weighted.weight N i * Real.log i ≤ Real.log (6 * (N:ℝ)) := by
    obtain ⟨h1,h2⟩ := Weighted.weight_mem hN hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have hli := Real.log_nonneg hi'
    exact ⟨by positivity,(mul_le_of_le_one_left hli h2).trans
      (Real.log_le_log (by linarith) (by exact_mod_cast hu))⟩
  rw [primePairs, ← nsmul_eq_mul, ← sum_const, sum_filter, sum_product]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  dsimp only
  split
  · rw [sq]
    exact mul_le_mul (hw i hi).2 (hw j hj).2 (hw j hj).1 hlog
  exact le_rfl

/-- Removing the weights yields a lower bound on the number of ordered pairs. -/
theorem goldbach_pair_count {N m : ℕ} (hN : 16 ≤ N) (hm : m ∈ evenBlock N)
    (h : m ∉ pairExceptions N (3/4)) :
    (N:ℝ) / (4000 * Real.log (6 * (N:ℝ))^2) ≤ (primePairs N m).card := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hl := Real.log_pos (show 1 < 6 * (N:ℝ) by linarith)
  rw [div_le_iff₀ (by positivity)]
  linarith only [goldbach_main_lower hN hm, goldbach_quarter hm h, weightedPairs_le hN m]

end
end GRHDeepExt
