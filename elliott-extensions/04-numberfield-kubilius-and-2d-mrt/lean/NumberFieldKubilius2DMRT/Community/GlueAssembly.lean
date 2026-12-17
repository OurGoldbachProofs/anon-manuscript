import NumberFieldKubilius2DMRT.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Downstream typed harvest bundle and assembly glue for Manuscript 04.
Accepts the 8 published `www.goldbach.tech` community lemma proofs as explicit typed fields
and discharges the local glue inequalities and stage closure interfaces with zero gaps.
-/

namespace NumberFieldKubilius2DMRT.Community

noncomputable section

/-- Typed bundle of all 8 parallel community tasks for Manuscript 04. -/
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
    (t01 : CommunityBooleanFiniteDifferenceAndFactorialTvBoundStmt)
    (t02 : CommunityAdjacentValuationCharfunGaussianEnvelopeStmt)
    (t03 : CommunityMultiscaleDyadicBudgetAndStoppingWitnessStmt)
    (t04 : CommunityShiftedArchimedeanBesselShearProfileStmt)
    (t05 : CommunityGaussianUnitCompatibilityAndModpConicStmt)
    (t06 : CommunityShiftedGaussianPrimeSquarefreeEulerLawStmt)
    (t07 : CommunityPolarCylinderArchimedeanHybridLargeSieveStmt)
    (t08 : CommunityBandHit2kMomentAndMinorArcPhaseBoundStmt)
    : CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06, t07, t08⟩

/-- Unconditional Gaussian integer norm multiplicativity (`Brahmagupta–Fibonacci identity`) matching
the `ℤ × ℤ` representation `N_g(x, y) = x^2 + y^2` and `mul_g` used across `Task05Stmt` and `Task06Stmt`. -/
theorem gaussian_norm_mul_identity (z w : ℤ × ℤ) :
    let N_g : ℤ × ℤ → ℤ := fun u => u.1 ^ 2 + u.2 ^ 2
    let mul_g : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun a b => (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
    N_g (mul_g z w) = N_g z * N_g w := by
  dsimp only
  ring

/-- Stage closure for Manuscript 04 assembling all-number-field finite-difference Kubilius coupling,
shifted Gaussian Bessel shear profile, shifted Gaussian prime squarefree density, and 2D polar-cylinder
hybrid large sieve (`(M + √Z)(T + √Z)`). -/
theorem numberfield_kubilius_and_2d_mrt_closure (B : CommunityHarvestBundle) :
    (∀ z w : ℤ × ℤ,
      (z.1 * w.1 - z.2 * w.2) ^ 2 + (z.1 * w.2 + z.2 * w.1) ^ 2 =
        (z.1 ^ 2 + z.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2)) ∧
    ((∑' l : ℕ, (((2 * (l + 2) : ℕ) : ℝ)) * ((2 : ℝ) ^ (- (l : ℤ)))) = 12) ∧
    Task01Stmt ∧ Task03Stmt ∧ Task04Stmt ∧ Task06Stmt ∧ Task07Stmt ∧ Task08Stmt := by
  exact ⟨gaussian_norm_mul_identity, B.h03.1.2, B.h01, B.h03, B.h04, B.h06, B.h07, B.h08⟩

end
end NumberFieldKubilius2DMRT.Community
