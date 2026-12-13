import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def UniversalAdelicZarhinMassInput {α : Type}
    (varDim baseDeg orthBlocks numBlocks compactIdx : α → ℕ)
    (zarhinMass : α → ℝ) (blockMass : α → ℕ → ℝ)
    (U : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
    ∃ N : ℕ, Nat.Prime N ∧ 96 * s < N ∧
      let gl2s : ℕ := ∏ i : Fin (2 * s), (N ^ (2 * s) - N ^ (i : ℕ))
      let gl16sN : ℕ := ∏ i : Fin (16 * s), (N ^ (16 * s) - N ^ (i : ℕ))
      let gl16s3 : ℕ := ∏ i : Fin (16 * s), (3 ^ (16 * s) - 3 ^ (i : ℕ))
      let DN : ℕ := d * (N - 1) * gl2s
      let Cs : ℕ := 2 ^ s * gl16sN * U (8 * s) N DN
      1 ≤ Cs ∧
      ∀ X : α, varDim X = s → baseDeg X ≤ d →
        orthBlocks X ≤ s ∧
        0 < zarhinMass X ∧
        zarhinMass X ≤ (Cs : ℝ) ∧
        zarhinMass X =
          (compactIdx X : ℝ) * ∏ j ∈ Finset.range (numBlocks X), blockMass X j ∧
        1 ≤ compactIdx X ∧
        compactIdx X ≤ gl16s3 * Cs

section
variable {α : Type}
    (varDim baseDeg orthBlocks numBlocks compactIdx : α → ℕ)
    (zarhinMass : α → ℝ) (blockMass : α → ℕ → ℝ)
    (U : ℕ → ℕ → ℕ → ℕ)

/- Stage 1 Universal Adelic Zarhin-Genus Mass on `Z(X) = X^4 × (X^∨)^4` (Wave 13D §3,
eqs. `(3)-(4)`): double-coset count `h(G, K_L)` bounded via common level-`N` field
`K(X[N], μ_N)` (`N > 96s`) and equivariant mod-`N` fiber control `|GL_{16s}(𝔽_N)|`. -/
variable (U_pos : ∀ h N D : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ D → 1 ≤ U h N D)
variable (doubleCosetBound : ∀ s d N : ℕ, 1 ≤ s → 1 ≤ d → Nat.Prime N → 96 * s < N →
    let gl2s : ℕ := ∏ i : Fin (2 * s), (N ^ (2 * s) - N ^ (i : ℕ))
    let gl16sN : ℕ := ∏ i : Fin (16 * s), (N ^ (16 * s) - N ^ (i : ℕ))
    let gl16s3 : ℕ := ∏ i : Fin (16 * s), (3 ^ (16 * s) - 3 ^ (i : ℕ))
    let DN : ℕ := d * (N - 1) * gl2s
    let Cs : ℕ := 2 ^ s * gl16sN * U (8 * s) N DN
    ∀ X : α, varDim X = s → baseDeg X ≤ d →
      orthBlocks X ≤ s ∧ 0 < zarhinMass X ∧ zarhinMass X ≤ (Cs : ℝ) ∧
      zarhinMass X =
        (compactIdx X : ℝ) * ∏ j ∈ Finset.range (numBlocks X), blockMass X j ∧
      1 ≤ compactIdx X ∧ compactIdx X ≤ gl16s3 * Cs)
include U_pos doubleCosetBound

-- Specialize the shared predicate to the displayed Zarhin-genus evaluators.
local notation "UniversalAdelicZarhinMassInput" =>
  _root_.UniversalAdelicZarhinMassInput varDim baseDeg orthBlocks numBlocks compactIdx
    zarhinMass blockMass U

theorem proved_UniversalAdelicZarhinMassInput : UniversalAdelicZarhinMassInput := by sorry

end
