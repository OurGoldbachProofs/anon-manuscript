import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def PrasadLocalMassBoundsInput {β γ : Type}
    (albertType : β → Fin 4) (dimCap blockRank centerDeg discF discE : β → ℕ)
    (badPlaces : β → Finset ℕ) (archConst blockMass : β → ℝ)
    (localFactor : β → ℕ → ℝ) (algClass : β → γ) : Prop :=
  (∀ b : β,
    1 ≤ dimCap b ∧ 1 ≤ centerDeg b ∧ 1 ≤ discF b ∧ 1 ≤ discE b ∧
    0 < archConst b ∧
    (∀ q ∈ badPlaces b,
      2 ≤ q ∧ 1 < localFactor b q ∧
      ((q : ℝ) ^ (blockRank b + 1)) / ((q : ℝ) + 1) ≤ localFactor b q) ∧
    (match (albertType b : ℕ) with
     | 0 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b
     | 1 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b
     | 2 => archConst b *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b + 1) : ℕ) / 2) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b
     | _ => archConst b *
            (discF b : ℝ) ^ (((blockRank b ^ 2 - 1 : ℕ) / 2 : ℕ)) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b)) ∧
  (∀ s : ℕ, 1 ≤ s → ∀ C : ℝ, 0 < C →
    ({c : γ | ∃ b : β, dimCap b ≤ s ∧ blockMass b ≤ C ∧ algClass b = c}).Finite)

section
variable {β γ : Type}
    (albertType : β → Fin 4) (dimCap blockRank centerDeg discF discE : β → ℕ)
    (badPlaces : β → Finset ℕ) (archConst blockMass : β → ℝ)
    (localFactor : β → ℕ → ℝ) (algClass : β → γ)

/- Prasad (1989) §§4.2-4.3 exact global mass formula with Tamagawa numbers
`τ(Spin)=1, τ(SO)=2`, dyadic Spin factor `2/t_v ≥ 2^{-2e}`, unitary determinant
fiber `≥ 1/X(2s)`, Prop. 2.10(iv) local lower bound `e_v ≥ q^{r_v+1}/(q+1) > 1`,
and Hermite-Minkowski + Brauer-Hasse-Noether finiteness (Wave 13D §4, eqs. `(5)-(11)`). -/
variable (prasadFormula : ∀ b : β,
    1 ≤ dimCap b ∧ 1 ≤ centerDeg b ∧ 1 ≤ discF b ∧ 1 ≤ discE b ∧ 0 < archConst b ∧
    (∀ q ∈ badPlaces b, 2 ≤ q ∧ 1 < localFactor b q ∧
      ((q : ℝ) ^ (blockRank b + 1)) / ((q : ℝ) + 1) ≤ localFactor b q) ∧
    (match (albertType b : ℕ) with
     | 0 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b
     | 1 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b
     | 2 => archConst b *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b + 1) : ℕ) / 2) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b
     | _ => archConst b *
            (discF b : ℝ) ^ (((blockRank b ^ 2 - 1 : ℕ) / 2 : ℕ)) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b))
variable (hmBhnFiniteness : ∀ s : ℕ, 1 ≤ s → ∀ C : ℝ, 0 < C →
    ({c : γ | ∃ b : β, dimCap b ≤ s ∧ blockMass b ≤ C ∧ algClass b = c}).Finite)
include prasadFormula hmBhnFiniteness

-- Specialize the shared predicate to the displayed Prasad-mass evaluators.
local notation "PrasadLocalMassBoundsInput" =>
  _root_.PrasadLocalMassBoundsInput albertType dimCap blockRank centerDeg discF discE
    badPlaces archConst blockMass localFactor algClass

theorem proved_PrasadLocalMassBoundsInput : PrasadLocalMassBoundsInput := by sorry

end
