import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import MalleConjectureAndStackyTamagawaSystems.MstExteriorForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem commutingVectors :
    ∀ x y : BitVector, carryForm x y = carryForm y x → x = 0 ∨ y = 0 ∨ x = y := by
  decide +kernel

theorem carryLine (x y : BitVector) (h : carryForm x y = carryForm y x) :
    x = 0 ∨ y = 0 ∨ x = y :=
  commutingVectors x y h

end MalleConjectureAndStackyTamagawaSystems
