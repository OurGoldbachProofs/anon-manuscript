import SolvableDescentAndGrunwaldSystems.SdgVariation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {X Y Z A : Type*} [AddCommGroup A]

theorem omit_left (g : Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta (fun _ => g) x u y v z w = 0 := sub_self _

theorem omit_middle (g : X → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta (fun i _ => g i) x u y v z w = 0 := by simp [delta, square]

theorem omit_right (g : X → Y → A) (x u : X) (y v : Y) (z w : Z) :
    delta (fun i j _ => g i j) x u y v z w = 0 := by simp [delta, square]

def faces (a : X → Y → A) (b : X → Z → A) (c : Y → Z → A) (i : X) (j : Y) (k : Z) : A :=
  a i j + b i k + c j k

theorem faces_vanish (a : X → Y → A) (b : X → Z → A) (c : Y → Z → A)
    (x u : X) (y v : Y) (z w : Z) :
    delta (faces a b c) x u y v z w = 0 := by
  simp only [delta, square, faces]
  abel

end SolvableDescentAndGrunwaldSystems
