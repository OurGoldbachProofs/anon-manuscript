import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def NonGrowingFieldDiscriminantInput {ι α : Type} (degree : ι → ℕ)
    (H : ι → ℝ) (h : ι → α → ℝ) (disc : ι → Finset α → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ b : ℝ, 1 ≤ b →
    let L := D * (b + 2 * Real.log (D + 1)) + Real.log (D + 1)
    let C := ((D : ℝ) - 1) * (Real.log 2 + 2 * (D + 1) * L)
    0 ≤ C ∧
      (∀ i, degree i ≤ D → ∀ T : Finset α, (∀ x ∈ T, h i x ≤ b * H i) →
        disc i T ≤ C * H i) ∧
      ∀ H₀ : ℝ, 1 ≤ H₀ →
        let U := ⌈(2 : ℝ)^D * Real.exp (D * b * H₀)⌉₊ + 1
        let N := 1 + D * (2*U + 1)^(D+1)
        ∀ i, degree i ≤ D →
        ∀ S : Finset α, (∀ x ∈ S, h i x ≤ b * H₀) → S.card ≤ N

section
variable {ι α : Type} (degree : ι → ℕ)
    (H : ι → ℝ) (h : ι → α → ℝ) (disc : ι → Finset α → ℝ)

/- A separating primitive element and the Mahler coefficient encoding.
The extra point outside the coefficient lists represents infinity. -/
variable (lower : ∀ i, 1 ≤ H i)
    (primitive : ∀ D : ℕ, 1 ≤ D → ∀ b : ℝ, 1 ≤ b → ∀ i, degree i ≤ D →
      ∀ T : Finset α, (∀ x ∈ T, h i x ≤ b * H i) → ∃ t : ℝ, 0 ≤ t ∧
        t ≤ D * (b * H i + 2 * Real.log (D+1)) + Real.log (D+1) ∧
        disc i T ≤ ((D : ℝ) - 1) * (Real.log 2 + 2 * (D+1) * t))
    (encode : ∀ (D : ℕ) (L : ℝ) (U : ℕ), 1 ≤ D → 0 ≤ L →
      (2 : ℝ)^D * Real.exp (D * L) < U → ∀ i, degree i ≤ D →
      ∀ S : Finset α, (∀ x ∈ S, h i x ≤ L) →
        Nonempty (S ↪ Option ((Fin (D+1) → Fin (2*U+1)) × Fin D)))
include lower primitive encode

-- Specialize the shared predicate to the displayed arithmetic evaluators.
local notation "NonGrowingFieldDiscriminantInput" => _root_.NonGrowingFieldDiscriminantInput degree H h disc

theorem proved_NonGrowingFieldDiscriminantInput : NonGrowingFieldDiscriminantInput := by sorry

end
