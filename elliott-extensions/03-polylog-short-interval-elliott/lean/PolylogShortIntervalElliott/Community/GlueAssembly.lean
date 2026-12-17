import PolylogShortIntervalElliott.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Downstream typed harvest bundle and assembly glue for Manuscript 03.
Accepts the 8 published `www.goldbach.tech` community lemma proofs as explicit typed fields
and discharges the local glue inequalities and stage closure interfaces with zero gaps.
-/

namespace PolylogShortIntervalElliott.Community

noncomputable section

/-- Typed bundle of all 8 parallel community tasks for Manuscript 03. -/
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
    (t01 : CommunityOrderedBandFirstKHitAndNonunitApSplitStmt)
    (t02 : CommunityRoughVaughanIdentityAndShiftDivisorTailStmt)
    (t03 : CommunitySl2MovingShiftRootTransportAndP1FibersStmt)
    (t04 : CommunityDiskPhaseLiftAndSlopeCellSpectralHolderStmt)
    (t05 : CommunityUnitSobolevAndSparseDirichletSupremumStmt)
    (t06 : CommunityWeightedBonferroniAndTwoClassApSieveStmt)
    (t07 : CommunityShiftedLegendreSumAndPolylogColemanVkStmt)
    (t08 : CommunityPrivatePrimeFlipAndShortWindowLowerBoundStmt)
    : CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06, t07, t08⟩

/-- Unconditional three-term spectral Hölder exponent identity matching `Task04Stmt` (`§3 Step 5`):
for every integer `R ≥ 2`, the exponents `2`, `2R/(R - 1)`, and `2R` satisfy exact reciprocal sum `1`:
`1 / 2 + (R - 1) / (2 * R) + 1 / (2 * R) = 1`. -/
theorem slope_cell_holder_reciprocal_sum (R : ℕ) (hR : 2 ≤ R) :
    (1 / 2 : ℝ) + (((R : ℝ) - 1) / (2 * (R : ℝ))) + (1 / (2 * (R : ℝ))) = 1 := by
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hR0]
  ring

/-- Blueprint stage closure for Manuscript 03 (`BandPattern/Extraction` + `ShiftKernel/RootTransport`
+ `PhaseLift/Moment` + `Sobolev/SparseDirichlet` + `LocalSieve/Assembly` + `ColemanVK`). -/
theorem polylog_short_interval_blueprint_closure (B : CommunityHarvestBundle) :
    (∀ R : ℕ, 2 ≤ R → (1 / 2 : ℝ) + (((R : ℝ) - 1) / (2 * (R : ℝ))) + (1 / (2 * (R : ℝ))) = 1) ∧
    Task01Stmt ∧ Task02Stmt ∧ Task03Stmt ∧ Task04Stmt ∧ Task05Stmt ∧ Task06Stmt ∧ Task07Stmt ∧ Task08Stmt := by
  exact ⟨slope_cell_holder_reciprocal_sum, B.h01, B.h02, B.h03, B.h04, B.h05, B.h06, B.h07, B.h08⟩

end
end PolylogShortIntervalElliott.Community
