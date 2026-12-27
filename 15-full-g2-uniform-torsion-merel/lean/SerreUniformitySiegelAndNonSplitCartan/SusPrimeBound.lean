import SerreUniformitySiegelAndNonSplitCartan.SusDegreeBounds
import SerreUniformitySiegelAndNonSplitCartan.SusMultiplicity
import SerreUniformitySiegelAndNonSplitCartan.SusTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

def ResidualUniform (F : Set CurveDatum) (d P : ℕ) : Prop :=
  ∀ E ∈ F, degree E.base ≤ d → ∀ p : Nat.Primes, P < p.val → FullSpecial (modImage E p)

theorem primeBoundFromCap {X : SiegelModel} {F : Set CurveDatum} {h : ℕ → ℕ}
    (dickson : DicksonInput) (lange : LangeRealization F X h) (kani : KaniRealization F X)
    {d b t : ℕ} (cap : PointCap X (d * 40924800) b)
    (large : ∀ p : Nat.Primes, t < p.val → 2 * b < h p.val) :
    ResidualUniform F d (max 29 (max t (4 * b + 1))) := by
  intro E he hd p hp
  have hp29 : 29 < p.val := by omega
  by_contra bad
  obtain ⟨J, hj, hi, cases⟩ := dickson p (modImage E p) (by omega) bad
  rcases cases with line|torus
  · obtain ⟨L, hl, f, rev, hr, hc⟩ := lange E he p J hp29 hj line
    exact (large p (by omega)).not_ge
      (orientationMultiplicity cap hl.1 (levelDegree hl hd hi) f rev hr hc)
  · obtain ⟨L, hl, f, hr, hc⟩ := kani E he p J hp29 hj torus
    have := signedMultiplicity cap hl.1 (levelDegree hl hd hi) f hr (fun a c heq => (factorClassification a c).mp (hc a c heq))
    omega

theorem serreByCounting {A : ℕ → ℕ → SiegelModel} {F : Set CurveDatum} {h : ℕ → ℕ}
    (br : Brunebarbe A) (av : Family383AV (A 2 29)) (tower : CyclotomicTower)
    (dickson : DicksonInput) (lange : LangeRealization F (A 2 29) h)
    (kani : KaniRealization F (A 2 29)) (grow : Heilbronn h) (d : ℕ) :
    ∃ P, 29 ≤ P ∧ ResidualUniform F d P := by
  obtain ⟨b, cap⟩ := uniformCap A br av tower (d * 40924800)
  obtain ⟨t, ht⟩ := grow (2*b)
  exact ⟨_, le_max_left _ _, primeBoundFromCap dickson lange kani cap ht⟩

end SerreUniformitySiegelAndNonSplitCartan
