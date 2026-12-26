import AffineShiftedStrip.CartierDeletion.TopLayers
import AffineShiftedStrip.ThreeStep.Results
import AffineShiftedStrip.CanonicalModulus
import AffineShiftedStrip.PhaseReduction
import AffineShiftedStrip.LaurentEdges
import AffineShiftedStrip.BinaryGap
import AffineShiftedStrip.BlockFraction
import AffineShiftedStrip.ComparisonRecords
import AffineShiftedStrip.EulerTopology
import AffineShiftedStrip.LineWeights
import AffineShiftedStrip.ProjectedCorner
import AffineShiftedStrip.MaskPolytope
import AffineShiftedStrip.QuarterProduct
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


open Record Finset in
/-- The full scalar corner splits into the same-record difference and
an explicitly small projected remainder. The matrix functional may use
an arbitrary record-dependent coefficient of modulus at most one. -/
theorem full_corner {H S ι : Type*} [Fintype H] [Fintype S] [Fintype ι]
    [DecidableEq S] (s : H → S) (x : ι → ℝ) (f : ι → H → ℝ) (c : ι → S → ℝ)
    (hc : ∀ i t, |c i t| ≤ 1) {d a ε : ℝ} (hd : 1 ≤ d)
    (lo : 1/4 < a) (hi : a < 1/2) (count : (Fintype.card ι:ℝ) ≤ d ^ (ε/2))
    (first : ∀ i, avg (fun h => |proj s (f i) h|) ≤ d ^ (-1+ε/2))
    (cap : ∀ i h, |f i h| ≤ d ^ (cutoff (x i)+ε/2)) :
    let D := fun h => ∑ i, c i (s h) * (d ^ ((1/2-a)*x i) * f i h)
    avg (fun h => (D h)^2) ≤ 1/2*paired s (fun h k => (D h-D k)^2) +
      (d ^ (3/4-3*a+ε))^2 := by
  intro D
  have h0 := projected_corner (α := 0) (s := s) x f hd lo hi count
    (by simpa only [mul_zero,add_zero] using first) cap
  rw [add_zero,Real.sqrt_le_left (by positivity)] at h0
  rw [second_moment s D]
  refine add_le_add_right ((avg_mono ?_).trans h0) _
  intro h
  have e : proj s D h = ∑ i, c i (s h) * shifted s d a (x i) (f i) h := by
    unfold proj mean D
    rw [sum_comm, Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [shifted,proj,mean,← mul_div_assoc, mul_sum]
    refine congrArg (· / _) (sum_congr rfl fun j hj => ?_)
    rw [(mem_filter.mp hj).2]
  rw [e,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc i _)

end AffineShiftedStrip
