import LabuteMildnessAndTameGaloisSystems.LmtSupportTest

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

/-- The degree-one part in the source letters of a multigraded reciprocal.
The coefficients are scaled by six. -/
def SourceSlice (s : ℤ) (a : ℕ → ℤ) : Prop :=
  ∀ j : ℕ, 6*a j = s*(j+3)*(j+2)*(j+1) - (s+1)*(j+2)*(j+1)*j

theorem source_negative (s : ℕ) (a : ℕ → ℤ) (h : SourceSlice s a) :
    a (3*s+1) < 0 := by
  have e := h (3*s+1)
  push_cast at e
  have k : 6*a (3*s+1) = -((3*(s:ℤ)+3)*(3*s+2)) := by
    rw [e]
    ring
  have hp : 0 < (3*(s:ℤ)+3)*(3*s+2) :=
    mul_pos (by omega) (by omega)
  omega

end LabuteMildnessAndTameGaloisSystems

end
