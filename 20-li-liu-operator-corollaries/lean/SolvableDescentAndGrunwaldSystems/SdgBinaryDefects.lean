import SolvableDescentAndGrunwaldSystems.SdgDefect
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Coordinates of the two central covers of the Klein group. -/
def binaryDefect (p q : ZMod 2) (x y : ZMod 2 × ZMod 2) :=
  p*x.1*y.1 + x.2*y.1 + q*x.2*y.2

theorem binary_factor (p q : ZMod 2) (x y z : ZMod 2 × ZMod 2) :
    binaryDefect p q x y + binaryDefect p q (x+y) z =
      binaryDefect p q y z + binaryDefect p q x (y+z) := by
  simp only [binaryDefect,Prod.fst_add,Prod.snd_add]
  ring

theorem binary_cocycle (p q : ZMod 2) :
    cocycle (fun x y : Multiplicative (ZMod 2 × ZMod 2) =>
      binaryDefect p q x.toAdd y.toAdd) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x y z => binary_factor p q x.toAdd y.toAdd z.toAdd⟩
  · change binaryDefect p q (0,0) _ = 0
    simp [binaryDefect]
  · change binaryDefect p q _ (0,0) = 0
    simp [binaryDefect]

end SolvableDescentAndGrunwaldSystems
