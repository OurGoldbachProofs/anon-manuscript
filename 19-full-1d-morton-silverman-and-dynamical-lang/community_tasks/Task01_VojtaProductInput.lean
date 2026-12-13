import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def VojtaProductInput {K : Type} [Field K] [CharZero K] {β : ℕ → Type}
    (degree : ∀ m, β m → ℕ) (coord : ∀ m, β m → Fin m → K)
    (height : ∀ m, β m → Fin m → ℝ) (disc unionCount : ∀ m, β m → ℝ) : Prop :=
  ∀ m D : ℕ, 1 ≤ m → 1 ≤ D →
    ∃ C : ℝ, 0 < C ∧ ∃ G : MvPolynomial (Fin m) ℚ, G ≠ 0 ∧
      ∀ x : β m, degree m x ≤ D → MvPolynomial.aeval (coord m x) G ≠ 0 →
        (1 / 2 : ℝ) * ∑ i, height m x i ≤ disc m x + unionCount m x + C

section
variable {K : Type} [Field K] [CharZero K] {β : ℕ → Type}
    (degree : ∀ m, β m → ℕ) (coord : ∀ m, β m → Fin m → K)
    (height : ∀ m, β m → Fin m → ℝ) (disc unionCount : ∀ m, β m → ℝ)

/- Product case of (4), with the log canonical and Segre heights identified.
The exceptional equations cut out a proper closed set in the affine chart. -/
variable (truncated : ∀ m D : ℕ, 1 ≤ m → 1 ≤ D → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∃ Z : Set (MvPolynomial (Fin m) ℚ), (∃ G ∈ Z, G ≠ 0) ∧
      ∀ x : β m, degree m x ≤ D → (∃ G ∈ Z, MvPolynomial.aeval (coord m x) G ≠ 0) →
        (∑ i, height m x i) ≤ disc m x + unionCount m x + ε * (∑ i, height m x i) + C)
include truncated

-- Specialize the shared predicate to the displayed arithmetic evaluators.
local notation "VojtaProductInput" => _root_.VojtaProductInput degree coord height disc unionCount

theorem proved_VojtaProductInput : VojtaProductInput := by sorry

end
