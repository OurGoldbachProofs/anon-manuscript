import SolvableDescentAndGrunwaldSystems.SdgMultiplicative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! A row of length three need not be a geometric progression. -/
theorem affine_three (α : ℤ →+ ℤ) (b : ℤ) :
    (α 1 + b) + (α 3 + b) = (α 2 + b) + (α 2 + b) := by
  have ht : α 1 + α 3 = α 2 + α 2 := by rw [← map_add,← map_add]; rfl
  omega

theorem affine_exclusion :
    ¬ ∃ (α : ℤ →+ ℤ) (b : ℤ), α 1 + b = 0 ∧ α 2 + b = 0 ∧ α 3 + b = 1 := by
  rintro ⟨α,b,h₁,h₂,h₃⟩
  have he := affine_three α b
  rw [h₁,h₂,h₃] at he
  norm_num at he

theorem prime_row_exclusion : ¬ ∃ a r : ℚ, a = 3 ∧ a*r = 5 ∧ a*r^2 = 7 := by
  rintro ⟨a,r,rfl,h,h'⟩
  have hr : r = 5/3 := by linarith
  rw [hr] at h'
  norm_num at h'

end SolvableDescentAndGrunwaldSystems
