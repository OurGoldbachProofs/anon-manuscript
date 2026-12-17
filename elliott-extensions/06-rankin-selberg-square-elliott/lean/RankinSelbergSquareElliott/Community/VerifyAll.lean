import RankinSelbergSquareElliott.Community.GlueAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
End-to-end harvest entry point and standard kernel foundation audit for Manuscript 06.
-/

namespace RankinSelbergSquareElliott.Community

noncomputable section

/-- Direct 8-argument harvest entry point: once the 8 parallel tasks on `www.goldbach.tech`
are resolved, supplying their imported theorem identifiers immediately produces the full
Manuscript 06 stage closure. -/
theorem harvest_entry_point
    (t01 : CommunityRankinSelbergDiagonalConvAndAdjointMeanStmt)
    (t02 : CommunityShortScaleGramDualityAndPerronFordKernelStmt)
    (t03 : CommunitySmoothMobiusInversionAndLocalTotientRatioStmt)
    (t04 : CommunityTwoSquarePadicCorrelationFactorConvergenceStmt)
    (t05 : CommunityShiftedOmegaGeneratingFactorNormalizationStmt)
    (t06 : CommunityLevel27CmEtaMod3SupportAndObstructionStmt)
    (t07 : CommunityPiltzArgumentSubmultAndAdjointApMajorantStmt)
    (t08 : CommunitySaitoKurokawaSpinThreeHalvesAsymptoticStmt)
    : CommunityHarvestBundle :=
  CommunityHarvestBundle.ofTasks t01 t02 t03 t04 t05 t06 t07 t08

#print axioms sato_tate_adjoint_mean_lt_one
#print axioms rankin_selberg_square_stage_closure
#print axioms harvest_entry_point

end
end RankinSelbergSquareElliott.Community
