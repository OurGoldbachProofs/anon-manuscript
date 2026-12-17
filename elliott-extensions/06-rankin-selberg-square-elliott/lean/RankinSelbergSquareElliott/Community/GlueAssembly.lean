import RankinSelbergSquareElliott.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Downstream typed harvest bundle and assembly glue for Manuscript 06.
Accepts the 8 published `www.goldbach.tech` community lemma proofs as explicit typed fields
and discharges the local glue inequalities and stage closure interfaces with zero gaps.
-/

namespace RankinSelbergSquareElliott.Community

noncomputable section

/-- Typed bundle of all 8 parallel community tasks for Manuscript 06. -/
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
    (t01 : CommunityRankinSelbergDiagonalConvAndAdjointMeanStmt)
    (t02 : CommunityShortScaleGramDualityAndPerronFordKernelStmt)
    (t03 : CommunitySmoothMobiusInversionAndLocalTotientRatioStmt)
    (t04 : CommunityTwoSquarePadicCorrelationFactorConvergenceStmt)
    (t05 : CommunityShiftedOmegaGeneratingFactorNormalizationStmt)
    (t06 : CommunityLevel27CmEtaMod3SupportAndObstructionStmt)
    (t07 : CommunityPiltzArgumentSubmultAndAdjointApMajorantStmt)
    (t08 : CommunitySaitoKurokawaSpinThreeHalvesAsymptoticStmt)
    : CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06, t07, t08⟩

/-- Unconditional strict sub-unity bound `3 * √3 / (2 * π) < 1` for the Sato–Tate adjoint prime mean
in `Task01Stmt` (`§2.2 eq. (2.1)`), proving that `1 - 3√3/(2π) > 0` yields a strictly positive
logarithmic saving exponent in Manuscript 06 Theorem A. -/
theorem sato_tate_adjoint_mean_lt_one :
    0 < 3 * Real.sqrt 3 / (2 * Real.pi) ∧
    3 * Real.sqrt 3 / (2 * Real.pi) < 1 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2pi_pos : 0 < 2 * Real.pi := by linarith
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨div_pos (mul_pos (by norm_num) hs3_pos) h2pi_pos, ?_⟩
  rw [div_lt_one h2pi_pos]
  have hsq : (3 * Real.sqrt 3) ^ 2 < (2 * Real.pi) ^ 2 := by
    have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (3 * Real.sqrt 3) ^ 2 = 9 * (Real.sqrt 3) ^ 2 := by ring
      _ = 27 := by rw [hs3_sq]; norm_num
      _ < 36 := by norm_num
      _ < (2 * Real.pi) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (2 * Real.pi - 3 * Real.sqrt 3)]

/-- Stage closure for Manuscript 06 connecting the exact adjoint mean `3√3/(2π) < 1`, short-scale
Perron–Ford Gram duality, two-newform `p`-adic Haar correlation factor, shifted `ω(n+h)` generating
normalization `H_w(1) = c_F`, and CM / Saito–Kurokawa sharpness obstructions. -/
theorem rankin_selberg_square_stage_closure (B : CommunityHarvestBundle) :
    ((2 / Real.pi) *
      intervalIntegral (fun t : ℝ => |4 * (Real.cos t) ^ 2 - 1| * (Real.sin t) ^ 2)
        0 Real.pi MeasureTheory.volume < 1) ∧
    Task01Stmt ∧ Task02Stmt ∧ Task03Stmt ∧ Task04Stmt ∧ Task05Stmt ∧ Task06Stmt ∧ Task08Stmt := by
  have hmean :
      (2 / Real.pi) *
        intervalIntegral (fun t : ℝ => |4 * (Real.cos t) ^ 2 - 1| * (Real.sin t) ^ 2)
          0 Real.pi MeasureTheory.volume =
        3 * Real.sqrt 3 / (2 * Real.pi) := B.h01.2
  refine ⟨?_, B.h01, B.h02, B.h03, B.h04, B.h05, B.h06, B.h08⟩
  rw [hmean]
  exact sato_tate_adjoint_mean_lt_one.2

end
end RankinSelbergSquareElliott.Community
