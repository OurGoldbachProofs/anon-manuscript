import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

abbrev BitVector := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2
abbrev CenterVector := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

/-- The first and last exterior coordinates are identified. -/
def carryForm (x y : BitVector) : CenterVector :=
  (x.1 * y.2.1 + x.2.2.1 * y.2.2.2, x.1 * y.2.2.1, x.1 * y.2.2.2,
    x.2.1 * y.2.2.1, x.2.1 * y.2.2.2)

theorem carryLeft (x y z : BitVector) :
    carryForm (x + y) z = carryForm x z + carryForm y z := by
  ext <;> simp [carryForm,add_mul]; ring

theorem carryRight (x y z : BitVector) :
    carryForm x (y + z) = carryForm x y + carryForm x z := by
  ext <;> simp [carryForm,mul_add]; ring

theorem carryZero (x : BitVector) : carryForm 0 x = 0 := by
  ext <;> simp [carryForm]

end MalleConjectureAndStackyTamagawaSystems
