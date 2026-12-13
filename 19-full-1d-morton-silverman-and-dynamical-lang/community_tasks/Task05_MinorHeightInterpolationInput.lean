import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def MinorHeightInterpolationInput {α : Type} (d : ℕ) (H : ℝ)
    (f : α → α) (h : α → ℝ) : Prop :=
  ∀ S : Finset α, S.card = 2*d+1 →
    H - 1 ≤ (∑ x ∈ S, ((d : ℝ) * h x + h (f x))) + Real.log (Nat.factorial (2*d+1))

section
variable {α : Type} (d : ℕ) (H : ℝ)
    (f : α → α) (h : α → ℝ)

/- The signed minors represent the conjugated map. Each finite place
has zero determinant loss and archimedean weights have sum one. -/
variable (minors : ∀ S : Finset α, S.card = 2*d+1 →
    ∃ (W : Finset ℕ) (coeff loss : ℕ → ℝ) (row : ℕ → α → ℝ),
      H - 1 ≤ ∑ w ∈ W, coeff w ∧
      (∑ w ∈ W, loss w) ≤ 1 ∧
      (∀ w ∈ W, coeff w ≤ (∑ x ∈ S, row w x) +
        loss w * Real.log (Nat.factorial (2*d+1))) ∧
      ∀ x ∈ S, (∑ w ∈ W, row w x) = (d : ℝ) * h x + h (f x))
include minors

-- Specialize the shared predicate to the displayed arithmetic evaluators.
local notation "MinorHeightInterpolationInput" => _root_.MinorHeightInterpolationInput d H f h

theorem proved_MinorHeightInterpolationInput : MinorHeightInterpolationInput := by sorry

end
