import GaussianTwoPointElliott.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Downstream typed harvest bundle and assembly glue for Manuscript 05.
Accepts the 8 published `www.goldbach.tech` community lemma proofs as explicit typed fields
and discharges the local glue inequalities and stage closure interfaces with zero gaps.
-/

namespace GaussianTwoPointElliott.Community

noncomputable section

/-- Typed bundle of all 8 parallel community tasks for Manuscript 05. -/
structure CommunityHarvestBundle : Prop where
  h01 : Task01Stmt
  h02 : Task02Stmt
  h03 : Task03Stmt
  h04 : Task04Stmt
  h05 : Task05Stmt
  h06 : Task06Stmt
  h07 : Task07Stmt
  h08 : Task08Stmt

/-- Zero-friction constructor assembling `CommunityHarvestBundle` directly from the 8 harvested
community theorem proofs. -/
theorem CommunityHarvestBundle.ofTasks
    (t01 : CommunityTiltedPaddingSincSquaredCollisionBoundStmt)
    (t02 : CommunityCenteredDilationSignAndFourFormSurvivalStmt)
    (t03 : CommunityWalshLowDegreeTruncationRwiseIndependenceStmt)
    (t04 : CommunityHighRankMinorCauchySchwarzEliminationStmt)
    (t05 : CommunityMinimalWitnessSubcoverPrivateSingletonsStmt)
    (t06 : CommunityIndependentLineTurnForestAndSuffixBoundStmt)
    (t07 : CommunityNonbacktrackingResolventSpectralTransferStmt)
    (t08 : CommunityDivisorOddPartSplitAndCtauBoundsStmt)
    : CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06, t07, t08⟩

/-- Unconditional positivity of each local Euler factor `1 - 2 / P^2` in `Task08Stmt` (`§11.3 eq. (11.3)`)
for all Gaussian prime ideal norms `P ≥ 2`, ensuring the truncated divisor collision constant `c_M`
lies strictly inside `(0, 1)`. -/
theorem local_divisor_collision_factor_bounds (P : ℕ) (hP : 2 ≤ P) :
    0 < 1 - 2 / ((P : ℝ) ^ 2) ∧ 1 - 2 / ((P : ℝ) ^ 2) < 1 := by
  have hP2 : (4 : ℝ) ≤ (P : ℝ) ^ 2 := by
    have h1 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    nlinarith
  have hpos : 0 < (P : ℝ) ^ 2 := by linarith
  constructor
  · have hdiv : 2 / ((P : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith
    linarith
  · have hdiv_pos : 0 < 2 / ((P : ℝ) ^ 2) := div_pos (by norm_num) hpos
    linarith

/-- Stage closure for Manuscript 05 combining tilted `5^ω` Fejér collision, Walsh `r`-wise independence
coupling, high-rank minor Cauchy–Schwarz decay, affine line-turn forest induction, Ihara–Bass `3m`
nonbacktracking spectral transfer, and strict `(0, 1)` Gaussian divisor collision bounds. -/
theorem gaussian_two_point_elliott_stage_closure (B : CommunityHarvestBundle) :
    (∀ P : ℕ, 2 ≤ P → 0 < 1 - 2 / ((P : ℝ) ^ 2) ∧ 1 - 2 / ((P : ℝ) ^ 2) < 1) ∧
    (∀ x : ℝ, |x| ≤ 1 → (Real.sin 1) ^ 2 ≤ (if x = 0 then 1 else Real.sin x / x) ^ 2) ∧
    Task03Stmt ∧ Task04Stmt ∧ Task06Stmt ∧ Task07Stmt ∧ Task08Stmt := by
  exact ⟨local_divisor_collision_factor_bounds, B.h01.1, B.h03, B.h04, B.h06, B.h07, B.h08⟩

end
end GaussianTwoPointElliott.Community
