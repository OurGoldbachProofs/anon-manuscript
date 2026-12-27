import CentralSimpleAlgebrasAndCubics.EisenWildUnits
import CentralSimpleAlgebrasAndCubics.WindowTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Eisen

namespace Wild

/-- The rational circle value on units, with the orientation given by `w`. -/
noncomputable def invariant (x : E) : AddCircle (1 : ℚ) :=
  Window.fraction 3 (character x)

theorem invariant_zero (x : E) (hx : ramified x ≠ 0) :
    invariant x = 0 ↔ ∃ a b c : E, ninth x = ninth (N a b c) := by
  rw [invariant,map_eq_zero_iff _ (Window.fraction_injective 3),kernel x hx]

theorem chartInvariant (z : E) (hr : (9 : ℤ) ∣ z.re) (hi : ¬ (3 : ℤ) ∣ z.im) :
    invariant z = ↑(1 / 3 : ℚ) ∧ invariant z ≠ 0 := by
  rw [invariant,(chart_one z hr hi).2]
  constructor
  · rw [Window.fraction_val,show (1 : ZMod 3).val = 1 from rfl,Nat.cast_one,Nat.cast_ofNat]
  · rw [ne_eq,map_eq_zero_iff _ (Window.fraction_injective 3)]
    exact one_ne_zero

end Wild

end Eisen
end CentralSimpleAlgebrasAndCubics
