import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! The derivative of the scalar equation can be invertible at a non-root. -/
def anisotropic (x : ZMod 3) : ZMod 3 := x^2 + 1

theorem anisotropic_empty : ∀ x, anisotropic x ≠ 0 := by decide

theorem derivative_nonzero : (2 : ZMod 3) * 1 ≠ 0 := by decide

theorem derivative_formula (x h : ZMod 3) :
    anisotropic (x+h) = anisotropic x + (2*x)*h + h^2 := by
  unfold anisotropic
  ring

theorem derivative_does_not_solve :
    (∃ x : ZMod 3, 2*x ≠ 0) ∧ ¬ ∃ x, anisotropic x = 0 :=
  ⟨⟨1,derivative_nonzero⟩,fun ⟨x,h⟩ => anisotropic_empty x h⟩

end SolvableDescentAndGrunwaldSystems
