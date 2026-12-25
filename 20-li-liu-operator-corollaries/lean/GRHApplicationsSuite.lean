module

public import GRHApplications.IntervalLimit
public import GRHApplications.ZeroCount
public import GRHApplications.TernaryGoldbach

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
open GRHPillars
open scoped Classical

/-- The two additive consequences of the same dyadic mean-square bound. -/
theorem goldbach_conclusions (hg : PrimitiveGRH) :
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 8 ≤ X →
      ((exceptions 4 X).card : ℝ) ≤ C * Real.sqrt X * Real.log (3 * (X:ℝ))^5) ∧
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ N = p₁ + p₂ + p₃) :=
  ⟨binary_goldbach_exceptional_grh hg, ternary_goldbach_grh hg⟩

end GRHApplications
