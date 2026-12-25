module

public import GRHApplications.BinaryExceptional

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Finset

/-- For every sufficiently large odd N, one of the even integers N-p with
p an odd prime avoids the binary exceptional set. -/
theorem ternary_goldbach_grh (hg : PrimitiveGRH) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ N = p₁ + p₂ + p₃ :=
  ternary_of_blocks (proved_blocks hg)

end
end GRHApplications
