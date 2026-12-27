import EffectiveZeroSpacingAndShortPrimes.BoundedGapModel
import EffectiveZeroSpacingAndShortPrimes.CombInversion
import EffectiveZeroSpacingAndShortPrimes.SimpleZeros
import EffectiveZeroSpacingAndShortPrimes.ZeroGaps
import EffectiveZeroSpacingAndShortPrimes.SharpnessWalls
import EffectiveZeroSpacingAndShortPrimes.LogAndSBounds
import EffectiveZeroSpacingAndShortPrimes.ExtremalMajorants
import EffectiveZeroSpacingAndShortPrimes.PointwiseShortPrimes
import EffectiveZeroSpacingAndShortPrimes.ShortIntervalVariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

theorem prime_gap_transfer (w : ℕ → ℝ) (n p q : ℕ)
    (hpq : p < q) (hq : q.Prime) (hmin : ∀ k : ℕ, k.Prime → p < k → q ≤ k)
    (main zeros trivial tail powers U : ℝ)
    (eq : IntervalFormula w n main zeros trivial)
    (hm : 854 / 1000 * (doubledMass finiteKnots : ℝ) - 1000 ≤ main)
    (hz : zeros ≤ 16*U + 2000)
    (hu : U ≤ 852811 + (curvature finiteKnots : ℝ) / (8 * 4096^2))
    (ht : tail ≤ 854 / 1000 * (4005 / 1000) * (tailCharge finiteKnots : ℝ) + 1000)
    (hp : powers ≤ 2000) (hr : trivial ≤ 1000)
    (hout : (∀ k ∈ Finset.range n, ¬ (k.Prime ∧ p < k ∧
        (k : ℝ) ≤ p + 855/1000 * Real.sqrt p * Real.log p)) →
      (∑ k ∈ Finset.range n, w k) ≤ tail + powers) :
    (q : ℝ) - p ≤ 855/1000 * Real.sqrt p * Real.log p := by
  have g := effective_margin main zeros trivial tail powers U hm hz hu ht hp hr
  obtain ⟨k, _, hk⟩ := gap_witness w n main zeros trivial tail powers _ eq hout g
  exact (next_prime p q hpq hq hmin _ ⟨k, hk⟩).2.1

theorem almost_all_transfer (ψ low high R : ℝ → ℝ) (X h δ F G B L ε : ℝ)
    (hx : 0 < X) (hh : 0 < h) (hd : 0 < δ) (he : 0 < ε)
    (eq : PrimeExplicit ψ R low high δ X h)
    (hi : SquareIntegrableOnBlock X (increment ψ δ h))
    (hl : SquareIntegrableOnBlock X low) (hi' : SquareIntegrableOnBlock X high)
    (hr : SquareIntegrableOnBlock X R)
    (lo : secondMoment X low ≤ 9 * h^2 * F)
    (up : secondMoment X high ≤ 324 * X^2 * G)
    (err : secondMoment X R ≤ B)
    (hf : F ≤ 4800 * (X/h) * L^2) (hg : G ≤ 211200 * (h/X) * L^2)
    (hb : B ≤ 100 * X * h * L^2) :
    badMeasure X (ε * δ * h) (increment ψ δ h) ≤
      varianceConstant * L^2 * X / (ε^2 * δ^2 * h) := by
  have h₁ := variance_via_form ψ low high R X h δ F G B eq hi hl hi' hr lo up err
  have h₂ := variance_explicit _ X h L F G B hx hh h₁ hf hg hb
  exact exceptional_set X h ε δ _ _ hh he hd hi (by linarith)

end EffectiveZeroSpacingAndShortPrimes
