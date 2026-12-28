import MalleConjectureAndStackyTamagawaSystems.MstExteriorGroup
import MalleConjectureAndStackyTamagawaSystems.MstExteriorLine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem commutingProjection (x y : ExteriorGroup) (h : x * y = y * x) :
    vectorPart x = 0 ∨ vectorPart y = 0 ∨ vectorPart x = vectorPart y := by
  apply carryLine
  have e := congrArg centerPart h
  change centerPart x + centerPart y + carryForm (vectorPart x) (vectorPart y) =
    centerPart y + centerPart x + carryForm (vectorPart y) (vectorPart x) at e
  rw [add_comm (centerPart y) (centerPart x)] at e
  exact add_left_cancel e

theorem squareVector (x : BitVector) : x + x = 0 := by
  ext <;> simp [CharTwo.add_self_eq_zero]

end MalleConjectureAndStackyTamagawaSystems
