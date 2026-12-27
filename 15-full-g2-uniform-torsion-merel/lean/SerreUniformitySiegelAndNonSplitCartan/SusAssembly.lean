import SerreUniformitySiegelAndNonSplitCartan.SusCore
import SerreUniformitySiegelAndNonSplitCartan.SusFactorials
import SerreUniformitySiegelAndNonSplitCartan.SusDTame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

noncomputable def factorialBound (d P : ℕ) (e : Nat.Primes → ℕ) :=
  d * ∏ p : lowPrimes P, (slSize p.val (e p.val)).factorial

theorem indexComparison (d P : ℕ) (e : Nat.Primes → ℕ)
    (he : ∀ p ∈ lowPrimes P, 0 < e p) :
    indexBound d (lowPrimes P) (fun p => 2 * e p) ≤ factorialBound d P e := by
  apply Nat.mul_le_mul_left
  exact Finset.prod_le_prod (fun p _ => doubleDepthFactorial _ _ (he _ p.property))

/-- A common threshold and a common index bound for the entire degree slice. -/
theorem uniformityAndIndex {A : ℕ → ℕ → SiegelModel} {F : Set CurveDatum} {h : ℕ → ℕ}
    (br : Brunebarbe A) (av : Family383AV (A 2 29)) (tower : CyclotomicTower)
    (lange : LangeRealization F (A 2 29) h)
    (kani : KaniRealization F (A 2 29)) (grow : Heilbronn h)
    (closed : CompactImage F) (small : FiniteLevelInput F) (det : WeilDeterminant F)
    (d : ℕ) (hd : 0 < d) :
    ∃ (P : ℕ) (e : Nat.Primes → ℕ), 29 ≤ P ∧ (∀ p ∈ lowPrimes P, 0 < e p) ∧
      ResidualUniform F d P ∧
      ∀ E ∈ F, degree E.base ≤ d → (imageOf E).FiniteIndex ∧
        (imageOf E).index ≤ indexBound d (lowPrimes P) (fun p => 2 * e p) ∧
        (imageOf E).index ≤ factorialBound d P e := by
  obtain ⟨P, hp, full⟩ := serreByCounting br av tower dickson lange kani grow d
  obtain ⟨e, he, hi⟩ := adelicFromResidual hd (by omega) full closed small smallCommutators det
  refine ⟨P, e, hp, he, full, ?_⟩
  intro E hE hdeg
  obtain ⟨pos, hb⟩ := hi E hE hdeg
  exact ⟨Subgroup.finiteIndex_iff.mpr pos.ne', hb, hb.trans (indexComparison d P e he)⟩

end SerreUniformitySiegelAndNonSplitCartan
