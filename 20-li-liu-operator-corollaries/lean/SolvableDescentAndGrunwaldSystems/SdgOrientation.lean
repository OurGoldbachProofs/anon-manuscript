import SolvableDescentAndGrunwaldSystems.SdgVariation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {X Y Z A : Type*} [AddCommGroup A]

/-- Signs in the one-based display of Theorem 12.1. -/
def printedCube (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) : A :=
  f x y z - f u y z - f x v z - f x y w +
    f u v z + f u y w + f x v w - f u v w

theorem printed_sign (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    printedCube f x u y v z w = -delta f x u y v z w := by
  unfold printedCube delta square
  abel

theorem reverse_first (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta f u x y v z w = -delta f x u y v z w := by
  unfold delta
  rw [neg_sub]

theorem torsion_sign (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    printedCube f x u y v z w = delta f x u y v z w ↔
      delta f x u y v z w + delta f x u y v z w = 0 := by
  rw [printed_sign, neg_eq_iff_add_eq_zero]

end SolvableDescentAndGrunwaldSystems
