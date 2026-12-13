import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def BakerIterationDeterminantInput {α : Type} (d : ℕ) (A H : ℝ)
    (canonical : α → ℝ) (T : Finset α) (e : α → α → ℝ)
    (good : ℕ → Prop) (basisVal : ℕ → ℕ → ℤ) (J : ℕ → Finset α → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ b : ℝ, 0 ≤ b →
    ∀ Q : Finset α, Q ⊆ T → Q.card = d^k → (∀ x ∈ Q, canonical x ≤ b * H) →
      (∀ w, 0 ≤ J k Q w ∧ (good w → basisVal k w = 0)) ∧
      let q := d^k
      (∑ x ∈ Q, ∑ y ∈ Q, e x y) ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1) * b * H +
        q * ((d : ℝ) - 1) * k * A * H + Real.log (Nat.factorial q))

section
variable {α : Type} (d : ℕ) (A H : ℝ)
    (canonical : α → ℝ) (T : Finset α) (e : α → α → ℝ)
    (good : ℕ → Prop) (basisVal : ℕ → ℕ → ℤ) (J : ℕ → Finset α → ℕ → ℝ)
variable [DecidablePred good]

/- A finite support for the product formula, the unit basis change and the
archimedean determinant loss. Heights in each row are ordinary iterate heights. -/
variable (hd : 2 ≤ d) (row : α → ℕ → ℝ)
    (comparison : ∀ x ∈ T, ∀ i, row x i ≤ (d : ℝ)^i * canonical x + A * H)
    (localData : ∀ k : ℕ, 1 ≤ k → ∀ Q : Finset α, Q ⊆ T → Q.card = d^k →
      (∀ w, 0 ≤ J k Q w ∧ (good w → basisVal k w = 0)) ∧
      ∃ (W : Finset ℕ) (weight : ℕ → ℝ) (arch : ℝ), (∀ w, 0 ≤ weight w) ∧
        -Real.log (Nat.factorial (d^k)) ≤ arch ∧
        (∑ x ∈ Q, ∑ y ∈ Q, e x y) =
          2 * ∑ w ∈ W with good w, weight w * J k Q w ∧
        (∑ w ∈ W, weight w * J k Q w) + arch =
          ((d : ℝ) - 1) * ∑ x ∈ Q, ∑ i ∈ Finset.range k, row x i)
include hd comparison localData

-- Specialize the shared predicate to the displayed arithmetic evaluators.
local notation "BakerIterationDeterminantInput" => _root_.BakerIterationDeterminantInput d A H canonical T e good basisVal J

theorem proved_BakerIterationDeterminantInput : BakerIterationDeterminantInput := by sorry

end
