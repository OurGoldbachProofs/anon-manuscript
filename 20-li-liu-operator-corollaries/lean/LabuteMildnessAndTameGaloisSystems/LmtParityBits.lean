import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

def diagonalBit (q : ℕ) := (q / 2) % 2

theorem square_free_case {q : ℕ} (h : q % 4 = 1) :
    diagonalBit q = 0 ∧ (q-1)/2 % 2 = 0 := by unfold diagonalBit; omega

theorem square_present_case {q : ℕ} (h : q % 4 = 3) :
    diagonalBit q = 1 ∧ (q-1)/2 % 2 = 1 := by unfold diagonalBit; omega

end LabuteMildnessAndTameGaloisSystems

end
