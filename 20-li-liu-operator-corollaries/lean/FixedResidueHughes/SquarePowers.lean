import FixedResidueHughes.Exponents

namespace FixedResidueHughes

def basePower (δ r : ℚ) := 1/2+δ-2*r
def freqPower (δ r η : ℚ) := 2*r+δ-η

theorem liftIdentity (δ r η : ℚ) :
    basePower δ r/2+r = 1/4+δ/2 ∧
    basePower δ r+r-(1/2-η) = δ+η-r ∧
    basePower δ r+4*r-(1/2+η) = freqPower δ r η ∧
    freqPower δ r η-2*r = δ-η := by
  unfold basePower freqPower
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem ordinaryDiagonal (δ r : ℚ) (hd : 0 ≤ δ) :
    (∃ η : ℚ, 0 ≤ η ∧ δ+η < r ∧ δ < η) ↔ 2*δ < r ∧ 0 < r := by
  constructor
  · rintro ⟨η,he,h₁,h₂⟩
    constructor <;> linarith
  rintro ⟨h,h'⟩
  exact ⟨r/2,by linarith,by linarith,by linarith⟩

theorem uniformInteger (δ r : ℚ) (hr : r ≤ 1/47) (hδ : 0 ≤ δ) (h : 2*δ < r) :
    let H := freqPower δ r (r/2)
    δ+r/2 < r ∧ H < 2*r ∧ 2*H+4*r+(H+4*r)/2 < basePower δ r/2 ∧
    basePower δ r < 1/2 := by
  unfold basePower freqPower
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem uniformPolynomial (δ r : ℚ) (hr : r ≤ 1/117) (hδ : 0 ≤ δ) (h : 2*δ < r) :
    let H := freqPower δ r (r/2)
    δ+r/2 < r ∧ H < 2*r ∧ 2*H+4*r+(H+4*r)/4 < basePower δ r/6 ∧
    basePower δ r < 1/2 := by
  unfold basePower freqPower
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem averagedBase (δ r : ℚ) (hr : r ≤ 1/35) (hδ : 0 ≤ δ) (h : 2*δ < r) :
    δ+r/2 < r ∧ freqPower δ r (r/2) < 2*r ∧
    2*freqPower δ r (r/2)+4*r < basePower δ r/2 ∧
    basePower δ r < 1/2 := by
  unfold basePower freqPower
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem averageCeiling (δ r η : ℚ) (h₁ : δ+η < r) (h₂ : δ < η)
    (hf : 2*freqPower δ r η+4*r < basePower δ r/2) : δ < 1/70 := by
  unfold freqPower basePower at hf
  linarith

theorem gridPoints :
    (1/500 : ℚ) < 1/234 ∧ (1/200 : ℚ) < 1/94 ∧ (1/100 : ℚ) < 1/94 ∧
    (1/94 : ℚ) < 1/70 ∧ (1/70 : ℚ) < 1/50 ∧
    (1/4 + 1/140 : ℚ) = 9/35 := by norm_num

/-- The four edges form a bipartite multigraph. The cycle counts two
normalizations by pair on each side. -/
def forestCost (r z vertices components : ℚ) :=
  vertices*r+(4-vertices+components)*(2*r+z)+(vertices-components)*z-8*r

theorem forestIdentity (r z vertices components : ℚ) :
    forestCost r z vertices components = (2*components-vertices)*r+4*z := by
  unfold forestCost
  ring

theorem connectedSavings (r z v : ℚ) (hr : 0 < r) (h : 4*z < r) (hv : 3 ≤ v) :
    forestCost r z v 1 < 0 ∧ forestCost r z 2 1-r < 0 ∧
    forestCost r z 4 2-r < 0 := by
  simp only [forestIdentity]
  refine ⟨?_,?_,?_⟩ <;> linarith only [mul_le_mul_of_nonneg_right hv hr.le,h]

theorem cycleRange (δ r η : ℚ) (hp : 0 < r) (he : 0 ≤ η)
    (h : 4*δ < r) (hb : δ+η < r) :
    let z := max 0 (δ-η)
    4*z < r ∧ r < 1/2-η-basePower δ r ∧ δ-η < r ∧
    freqPower δ r η ≤ 2*r+z ∧ 2*(2*r+z)-r-4*r < 0 := by
  dsimp only
  unfold freqPower basePower
  rcases le_total 0 (δ-η) with hm|hm
  · rw [max_eq_right hm]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left hm]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem cycleInteger (δ η : ℚ) (hu : δ ≤ 11/5000)
    (h : 0 ≤ η) (hn : δ+η < 1/100) :
    let r : ℚ := 1/100
    let H := freqPower δ r η
    4*δ < r ∧ 4*H+8*r+(H+12*r)/2 < basePower δ r/2 ∧
    8*r+4*δ < 1/2-η ∧ δ+η < r := by
  dsimp only
  unfold freqPower basePower
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem cycleField (δ η : ℚ) (hu : δ ≤ 9/10000)
    (h : 0 ≤ η) (hn : δ+η < 19/5000) :
    let r : ℚ := 19/5000
    let H := freqPower δ r η
    4*δ < r ∧ 4*H+8*r+(H+12*r)/4 < basePower δ r/6 ∧
    8*r+4*δ < 1/2-η ∧ δ+η < r := by
  dsimp only
  unfold freqPower basePower
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem cycleAverage (δ η : ℚ) (hu : δ ≤ 3/1000)
    (h : 0 ≤ η) (hn : δ+η < 13/1000) :
    let r : ℚ := 13/1000
    let H := freqPower δ r η
    4*δ < r ∧ 4*H+8*r < basePower δ r/2 ∧
    8*r+4*δ < 1/2-η ∧ δ+η < r := by
  dsimp only
  unfold freqPower basePower
  refine ⟨?_,?_,?_,?_⟩ <;> linarith


/-- Retaining the difference in the second square restricts one Fourier sum. -/
def differencePower (δ r η : ℚ) := 2*r-δ-η

theorem retainedDifference (δ r η : ℚ) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (h : δ+η < r) :
    r < differencePower δ r η ∧ differencePower δ r η ≤ 2*r ∧
    r < freqPower δ r η ∧
    1/2-η-basePower δ r = differencePower δ r η := by
  unfold differencePower freqPower basePower
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem sharperTwo (δ r α β : ℚ) (hd : 0 ≤ δ) (h : 2*δ < r)
    (hu : (r ≤ 1/43 ∧ α = 1/2 ∧ β = 1/2) ∨
      (r ≤ 1/105 ∧ α = 1/6 ∧ β = 1/4) ∨ (r ≤ 1/31 ∧ α = 1/2 ∧ β = 0)) :
    let H := freqPower δ r (r/2)
    δ+r/2 < r ∧ H < 2*r ∧ 2*H+3*r+β*(H+4*r) < α*basePower δ r ∧
    basePower δ r < 1/2 := by
  dsimp only
  unfold freqPower basePower
  rcases hu with ⟨h₁,rfl,rfl⟩|⟨h₁,rfl,rfl⟩|⟨h₁,rfl,rfl⟩ <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem sharperCeiling (δ r η : ℚ) (h₁ : δ+η < r) (h₂ : δ < η)
    (h : 2*freqPower δ r η+3*r < basePower δ r/2) : δ < 1/62 := by
  unfold freqPower basePower at h
  linarith

/-- The two exceptional layouts now use both colours or both components.
A repeated prime on one row costs one free prime. -/
theorem twoPositions (δ r η : ℚ) (hr : 0 < r) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (hu : 5*δ < 2*r) (h : δ+η < r) :
    let z := max 0 (δ-η)
    let B := differencePower δ r η
    2*z < r ∧ 4*z < B ∧ 4*z < 2*r ∧
    forestCost r z 2 1-2*r < 0 ∧ forestCost r z 3 1-r < 0 ∧
    forestCost r z 4 1 < 0 ∧ forestCost r z 4 2-B < 0 ∧
    r-r ≤ 2*r-B := by
  dsimp only
  simp only [forestIdentity,differencePower]
  rcases le_total 0 (δ-η) with h₁|h₁
  · rw [max_eq_right h₁]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h₁]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem sharperCycle (δ r η α β : ℚ) (he : 0 ≤ η)
    (h : δ+η < r) (hu : 5*δ < 2*r)
    (hc : (r = 5/416 ∧ α = 1/2 ∧ β = 1/2) ∨
      (r = 1/200 ∧ α = 1/6 ∧ β = 1/4) ∨ (r = 5/272 ∧ α = 1/2 ∧ β = 0)) :
    let H := freqPower δ r η
    let B := differencePower δ r η
    4*H+8*r-3*B+β*(H+12*r) < α*basePower δ r ∧
    2*H+4*r+β*(H+4*r) < α*basePower δ r ∧
    8*r+4*δ < 1/2-η ∧ 2*δ < r := by
  dsimp only
  unfold freqPower differencePower basePower
  rcases hc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem sharperEndpoints :
    (1/70 : ℚ) < 1/62 ∧ (1/62 : ℚ) < 1/50 ∧
    (1/4+1/124 : ℚ) = 8/31 ∧ (1/4+1/272 : ℚ) = 69/272 ∧
    (2/5 : ℚ)*(5/416) = 1/208 ∧ (2/5 : ℚ)*(1/200) = 1/500 ∧
    (2/5 : ℚ)*(5/272) = 1/136 := by norm_num

end FixedResidueHughes
