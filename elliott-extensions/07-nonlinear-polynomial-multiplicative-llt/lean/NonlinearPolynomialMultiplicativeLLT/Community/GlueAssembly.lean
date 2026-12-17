import NonlinearPolynomialMultiplicativeLLT.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Downstream typed harvest bundle and assembly glue for Manuscript 07.
Accepts the 8 published `www.goldbach.tech` community lemma proofs as explicit typed fields
and discharges the local glue inequalities and stage closure interfaces with zero gaps.
-/

namespace NonlinearPolynomialMultiplicativeLLT.Community

noncomputable section

/-- Typed bundle of all 8 parallel community tasks for Manuscript 07. -/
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
    (t01 : CommunityDistinctDegreeTwoAdmissibleBasesTheoremStmt)
    (t02 : CommunityShortDifferenceArchimedeanRotationTrapStmt)
    (t03 : CommunityDualStepWeightAndDegreeGapPhaseBasisStmt)
    (t04 : CommunitySlidingWindowIntegralAndCellMeanOrthogonalityStmt)
    (t05 : CommunityPigeonhole32arcPoweringPretentiousBoundStmt)
    (t06 : CommunitySignedShiftValidDomainVariationAndCrtStmt)
    (t07 : CommunityBernsteinMgfAndEvenTaylorMomentTransferStmt)
    (t08 : CommunityPolynomialRootCovarianceAndGaussianStepStmt)
    : CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06, t07, t08⟩

/-- Unconditional positivity of the power-saving exponent `κ = (1 - d / D) / 2` in `Task02Stmt`
(`§3.2 eq. (3.4)`) whenever the sub-maximal difference degree satisfies `d < D` and `1 ≤ D`. -/
theorem submaximal_difference_kappa_pos (d D : ℕ) (hD : 1 ≤ D) (hd : d < D) :
    0 < (1 - (d : ℝ) / (D : ℝ)) / 2 ∧ (1 - (d : ℝ) / (D : ℝ)) / 2 ≤ 1 / 2 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hd_lt : (d : ℝ) < (D : ℝ) := by exact_mod_cast hd
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdiv_lt : (d : ℝ) / (D : ℝ) < 1 := (div_lt_one hD_pos).mpr hd_lt
  have hdiv_nonneg : 0 ≤ (d : ℝ) / (D : ℝ) := div_nonneg hd_nonneg hD_pos.le
  constructor <;> linarith

/-- Stage closure for Manuscript 07 combining the exact two-admissible-bases theorem (`admSet.card = 2`),
sub-maximal Archimedean rotation trap, degree-gap `x`-cancellation phase basis, sliding-window AP cell
orthogonality, 32-arc powering transfer, valid-domain CRT discrepancy, and Bernstein moment-to-Gaussian LLT. -/
theorem nonlinear_polynomial_llt_stage_closure (B : CommunityHarvestBundle) :
    (∀ d D : ℕ, 1 ≤ D → d < D → 0 < (1 - (d : ℝ) / (D : ℝ)) / 2) ∧
    Task01Stmt ∧ Task02Stmt ∧ Task03Stmt ∧ Task04Stmt ∧ Task05Stmt ∧ Task06Stmt ∧ Task07Stmt ∧ Task08Stmt := by
  exact ⟨fun d D hD hd => (submaximal_difference_kappa_pos d D hD hd).1,
    B.h01, B.h02, B.h03, B.h04, B.h05, B.h06, B.h07, B.h08⟩

end
end NonlinearPolynomialMultiplicativeLLT.Community
