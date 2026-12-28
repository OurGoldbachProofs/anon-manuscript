import SolvableDescentAndGrunwaldSystems.SdgVariation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {X Y Z A : Type*} [AddCommGroup A]

theorem join_left (f : X → Y → Z → A) (x p u : X) (y v : Y) (z w : Z) :
    delta f x p y v z w + delta f p u y v z w = delta f x u y v z w := by
  unfold delta
  abel

theorem join_middle (f : X → Y → Z → A) (x u : X) (y q v : Y) (z w : Z) :
    delta f x u y q z w + delta f x u q v z w = delta f x u y v z w := by
  simp only [delta, square]
  abel

theorem join_right (f : X → Y → Z → A) (x u : X) (y v : Y) (z r w : Z) :
    delta f x u y v z r + delta f x u y v r w = delta f x u y v z w := by
  simp only [delta, square]
  abel

theorem degenerate (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z)
    (h : x = u ∨ y = v ∨ z = w) : delta f x u y v z w = 0 := by
  rcases h with rfl | rfl | rfl <;> simp [delta, square]

end SolvableDescentAndGrunwaldSystems
