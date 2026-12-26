module

public import GRHDeepSuite
public import GRHDeepExt.APGapMoment
public import GRHDeepExt.APMertensAll
public import GRHDeepExt.Chebyshev
public import GRHDeepExt.HigherMoments
public import GRHDeepExt.EulerProduct
public import GRHDeepExt.LogDerivOne
public import GRHDeepExt.GoldbachCounts
public import GRHDeepExt.GoldbachTernary

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
open GRHPillars GRHDeep Finset Real

/-- In this range all the final gaps fit the same moment budget as the interior gaps. -/
theorem ap_gap_second_moment_short (hg : PrimitiveGRH) (X : ℝ) (q : ℕ) (hx : 4 ≤ X)
    (hq : 1 ≤ q) (hqx : (q:ℝ) ≤ X) (h : (q.totient:ℝ)^2 * log (3*X) ≤ X) :
    (∑ a ∈ reduced q, ∑ p ∈ apLeft q a X, (apGap q a p:ℝ)^2) ≤
      5 * 10^89 * (q.totient:ℝ)^2 * X * log (3*X)^3 := by
  have hl := one_le_log (by linarith : 4 ≤ 3*X)
  have he := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (q.totient:ℝ)^2 * log (3*X)^3 by positivity)
  refine (ap_gap_second_moment hg X q hx hq hqx).trans ?_
  linarith only [he,show 0 ≤ (q.totient:ℝ)^2 * X * log (3*X)^3 by positivity]

/-- The analytic expression occurring in the imaginary quadratic class number
formula. This statement only involves a real-valued Dirichlet character. -/
theorem scaled_L_lower (hg : PrimitiveGRH) {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (hr : ∀ a, (χ a).im = 0) :
    √(d:ℝ) / (400 * π * log (log (3 * (d:ℝ)))) ≤
      √(d:ℝ) / π * (χ.LFunction 1).re := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (littlewood_explicit_real χ hg hd hχ hr).2
    (by positivity))
  exact le_of_eq (by ring)

/-- One exceptional set controls both the weighted asymptotic and the
number of ordered prime pairs. -/
theorem goldbach_many_pairs (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N) (ε : ℝ)
    (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ E ⊆ evenBlock N,
      (E.card:ℝ) ≤ (11 * 10^60 / ε^2) * √(N:ℝ) * log (3 * (N:ℝ))^3 ∧
      ∀ m ∈ evenBlock N \ E,
        |weightedPairs N m - singularSeries m * Weighted.pairMass N m| ≤
          ε * (singularSeries m * Weighted.pairMass N m) ∧
        (1-ε) * singularSeries m * Weighted.pairMass N m / log (6 * (N:ℝ))^2 ≤
          (primePairs N m).card ∧
        (1-ε) * N / (1000 * log (6 * (N:ℝ))^2) ≤ (primePairs N m).card := by
  refine ⟨pairExceptions N ε, filter_subset _ _, goldbach_relative_exceptions hg N hN ε he,?_⟩
  intro m hm
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hm
  have hb := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  have hnr : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hl := log_pos (show 1 < 6 * (N:ℝ) by linarith)
  have hcount : (1-ε) * singularSeries m * Weighted.pairMass N m ≤
      (primePairs N m).card * log (6 * (N:ℝ))^2 := by
    linarith only [(abs_le.mp hb).1,weightedPairs_le hN m]
  refine ⟨hb,(div_le_iff₀ (by positivity)).mpr hcount,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [hcount,mul_le_mul_of_nonneg_left (goldbach_main_lower hN hm) (sub_nonneg.mpr hu)]

end GRHDeepExt
