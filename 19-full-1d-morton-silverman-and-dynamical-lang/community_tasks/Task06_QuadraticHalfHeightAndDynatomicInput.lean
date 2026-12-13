import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def QuadraticHalfHeightAndDynatomicInput {α : Type} (D : ℕ)
    (portrait : ℕ → ℕ → Set α) (disc hc : α → ℝ) (base : ℕ → ℝ)
    (slope : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, 1 ≤ n →
    (∀ x ∈ portrait m n, disc x ≤ ((D : ℝ) - 1) * hc x + C) ∧
    base n + 1/2 * max 0 ((m : ℝ) - 1) ≤ slope m n ∧
    ((∀ x ∈ portrait m n, disc x ≤ ((D : ℝ) - 1) * hc x + C) →
      (D : ℝ) - 1 < slope m n → (portrait m n).Finite)

section
variable {α : Type} (D : ℕ)
    (portrait : ℕ → ℕ → Set α) (disc hc : α → ℝ) (base : ℕ → ℝ)
    (slope : ℕ → ℕ → ℝ)

/- Primitive-element height, normalized Riemann–Hurwitz recursion,
curve height comparison off a finite exception, and bounded-height finiteness. -/
variable (hD : 1 ≤ D)
    (half : ∃ L : ℝ, 0 ≤ L ∧ ∀ m n, 1 ≤ n → ∀ x ∈ portrait m n, ∃ t : ℝ,
      t ≤ hc x / 2 + L ∧ disc x ≤ ((D : ℝ) - 1) * (2*t + Real.log 2))
    (ram : ∀ n, 1 ≤ n → slope 0 n = base n ∧ slope 1 n = base n ∧
      ∀ m, 1 ≤ m → slope m n + 1/2 ≤ slope (m+1) n)
    (curve : ∀ m n, 1 ≤ n → ∀ s : ℝ, 0 < s → s < slope m n →
      ∃ (C : ℝ) (E : Set α), E.Finite ∧ ∀ x ∈ portrait m n, x ∉ E →
        s * hc x ≤ disc x + C)
    (north : ∀ m n, 1 ≤ n → ∀ L, {x ∈ portrait m n | hc x ≤ L}.Finite)
include hD half ram curve north

-- Specialize the shared predicate to the displayed arithmetic evaluators.
local notation "QuadraticHalfHeightAndDynatomicInput" => _root_.QuadraticHalfHeightAndDynatomicInput D portrait disc hc base slope

theorem proved_QuadraticHalfHeightAndDynatomicInput : QuadraticHalfHeightAndDynatomicInput := by sorry

end
