import AffineShiftedStrip.BinaryResonance
import AffineShiftedStrip.CharacterAverage
import AffineShiftedStrip.ConductorLayer
import AffineShiftedStrip.Counting
import AffineShiftedStrip.DivisorConvolution
import AffineShiftedStrip.GlobalSlope
import AffineShiftedStrip.Hankel
import AffineShiftedStrip.KlProduct
import AffineShiftedStrip.KlTruncated
import AffineShiftedStrip.LiteralCenter
import AffineShiftedStrip.LocalSolutions
import AffineShiftedStrip.PolynomialCRT

namespace AffineShiftedStrip
open Filter Topology
open scoped Classical

/-- Uniform compressed decay, the two operator obstructions, densities and the prime-power
example attaining the characteristic-two exponent. -/
theorem affineSummary (a u : ℝ) (lo : 1/4 < a) (hi : a < 1/2) (hu : 3 ≤ u) :
    (∀ x, corner a u x ≤ 1/2-2*a ∧ 1/2-2*a < 0) ∧
    (∀ M : ℝ, ∀ᶠ d : ℕ in atTop, ∀ h : Binary.RingPoly, h.natDegree = d →
      ∃ P : Binary.RingPoly, P.Monic ∧ Prime P ∧ ¬P ∣ h ∧
        (∀ q : Binary.RingPoly, q.Monic → Prime q → ¬q ∣ h → P.natDegree ≤ q.natDegree) ∧
        M < |Binary.bEntry h P a|) ∧
    (∀ {K : Type*} [Field K] [Fintype K] (h : Polynomial K), h.Monic → ¬ IsUnit h →
      ∃ m : ℕ, 0 < m ∧ PrimeLayers.mass h m < (Fintype.card K:ℝ)^m ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n => |PrimeLayers.literalEntry h a m (φ n)|) atTop atTop) ∧
    Tendsto BinaryDensity.squarefreeRate atTop (𝓝 (1/9)) ∧
    Tendsto BinaryDensity.repeatedRate atTop (𝓝 (7/18)) ∧
    (∀ m : ℕ, ∀ hm : 0 < m, Kloosterman.kl
      (Kloosterman.Truncated.character (6*m) (by omega)) 1 1 = (2:ℂ)^(4*m)) :=
  ⟨fun x => compressedDecay a u x lo hi hu, Binary.uniformFailure a (by linarith) hi.le,
    by
      intro K _ _ h hh hu
      obtain ⟨m,hm,gap,_,_,φ,hφ,_,ht⟩ := PrimeLayers.literal_unbounded hh hu a hi
      exact ⟨m,hm,gap,φ,hφ,ht⟩,
    BinaryDensity.squarefree_limit,
    BinaryDensity.repeated_limit, Kloosterman.Truncated.sharpPolynomial⟩

end AffineShiftedStrip
