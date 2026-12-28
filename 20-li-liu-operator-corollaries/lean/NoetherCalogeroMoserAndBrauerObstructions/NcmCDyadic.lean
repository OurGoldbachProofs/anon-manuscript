import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

/-- At the exceptional place a valuation obstruction survives. -/
theorem dyadicSixteen : ¬ ∃ x : ℚ_[2], x ^ 8 = 16 := by
  rintro ⟨x, h⟩
  have hp : Padic.valuation (2 : ℚ_[2]) = 1 := by
    simp
  have hv := congrArg Padic.valuation (show x ^ 8 = (2 : ℚ_[2]) ^ 4 by rw [h]; norm_num)
  rw [Padic.valuation_pow, Padic.valuation_pow, hp] at hv
  omega

theorem rationalSixteen : ¬ ∃ x : ℚ, x ^ 8 = 16 := by
  rintro ⟨x, h⟩
  apply dyadicSixteen
  refine ⟨x, ?_⟩
  exact_mod_cast h

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
