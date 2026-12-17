import QuasipolynomialUsMultiplicative.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Downstream typed harvest bundle and assembly glue for Manuscript 02.
Accepts the 8 published `www.goldbach.tech` community lemma proofs as explicit typed fields
and discharges the local glue inequalities and stage closure interfaces with zero gaps.
-/

namespace QuasipolynomialUsMultiplicative.Community

noncomputable section

/-- Typed bundle of all 8 parallel community tasks for Manuscript 02. -/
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
    (t01 : CommunityZeroExtendedCyclicGowersCubeAndPolyTwistStmt)
    (t02 : CommunityPretentiousContractionDistanceTriangleStmt)
    (t03 : CommunityAdaptiveBandBonferroniAndRamareSplitStmt)
    (t04 : CommunityAbelianFourCornerAndApAbelReductionStmt)
    (t05 : CommunityShortWindowArchimedeanTwistObstructionStmt)
    (t06 : CommunityPrimePowerDefectConvolutionAndTailBoundStmt)
    (t07 : CommunityFp2GeneralizedVonNeumannSlot0ScaleStmt)
    (t08 : CommunityCrtBoxTvAndSharedPairFp2CovarianceStmt)
    : CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06, t07, t08⟩

/-- Unconditional cyclic Gowers padding-modulus separation: choosing `R = 4 * H + 1` satisfies
the wrap-around exclusion threshold `4 * H < R` and positivity `1 ≤ R` for every `H ≥ 1`. -/
theorem cyclic_gowers_modulus_admissible (H : ℕ) (hH : 1 ≤ H) :
    1 ≤ 4 * H + 1 ∧ 4 * H < 4 * H + 1 := by
  omega

/-- Stage closure combining zero-extended cyclic Gowers `U^s` invariance (`Task01Stmt`),
contraction pretentious distance triangle inequality (`Task02Stmt`), short-window Archimedean
obstruction (`Task05Stmt`), and `F_p^2` generalized von Neumann + CRT covariance (`Task07Stmt`, `Task08Stmt`). -/
theorem quasipolynomial_us_nilsequence_stage_closure (B : CommunityHarvestBundle) :
    (∀ H : ℕ, 1 ≤ H → 4 * H < 4 * H + 1) ∧
    Task01Stmt ∧ Task02Stmt ∧ Task05Stmt ∧ Task07Stmt ∧ Task08Stmt := by
  refine ⟨fun H hH => (cyclic_gowers_modulus_admissible H hH).2, B.h01, B.h02, B.h05, B.h07, B.h08⟩

end
end QuasipolynomialUsMultiplicative.Community
