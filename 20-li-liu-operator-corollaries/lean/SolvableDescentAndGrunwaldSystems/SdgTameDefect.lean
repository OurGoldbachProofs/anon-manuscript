import SolvableDescentAndGrunwaldSystems.SdgBinaryDefects
import SolvableDescentAndGrunwaldSystems.SdgCommuting
import SolvableDescentAndGrunwaldSystems.SdgTrilinear

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

theorem binary_skew (p q : ZMod 2) (x y : ZMod 2 × ZMod 2) :
    binaryDefect p q x y - binaryDefect p q y x = x.2*y.1 - y.2*x.1 := by
  unfold binaryDefect
  ring

theorem binary_nonsplit (p q : ZMod 2) :
    ¬ ∃ u, solvesDefect (fun x y => binaryDefect p q x.toAdd y.toAdd)
      (MonoidHom.id (Multiplicative (ZMod 2 × ZMod 2))) u := by
  apply commuting_obstruction _ _ (Multiplicative.ofAdd (0,1))
    (Multiplicative.ofAdd (1,0)) (mul_comm _ _)
  change binaryDefect p q (0,1) (1,0) ≠ binaryDefect p q (1,0) (0,1)
  simp [binaryDefect]

theorem defect_square (p q : ZMod 2) (x u y v : ZMod 2 × ZMod 2) :
    square (binaryDefect p q) x u y v = binaryDefect p q (u-x) (v-y) := by
  simp [square,binaryDefect]
  ring

end SolvableDescentAndGrunwaldSystems
