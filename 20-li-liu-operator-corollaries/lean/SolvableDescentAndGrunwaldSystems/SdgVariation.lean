import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Forward differences on arbitrary products. The base corner has sign minus. -/
variable {X Y Z A : Type*} [AddCommGroup A]

def square (f : X → Y → A) (x u : X) (y v : Y) : A :=
  (f u v - f u y) - (f x v - f x y)

def delta (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) : A :=
  square (f u) y v z w - square (f x) y v z w

theorem corners (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta f x u y v z w =
      f u v w - f u v z - f u y w - f x v w +
      f u y z + f x v z + f x y w - f x y z := by
  simp only [delta, square]
  abel

theorem delta_as_square (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta f x u y v z w = square (fun b c => f u b c - f x b c) y v z w := by
  simp only [delta, square]
  abel

end SolvableDescentAndGrunwaldSystems
