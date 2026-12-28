import SolvableDescentAndGrunwaldSystems.SdgLinearity
import SolvableDescentAndGrunwaldSystems.SdgFaces
import Mathlib.Algebra.Group.Hom.Instances

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {X Y Z A : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup A]

theorem extract_pair (B : X →+ Y →+ A) (x u : X) (y v : Y) :
    square (fun i j => B i j) x u y v = B (u - x) (v - y) := by
  simp only [square, map_sub, AddMonoidHom.sub_apply]
  abel

theorem extract_triple (T : X →+ Y →+ Z →+ A) (x u : X) (y v : Y) (z w : Z) :
    delta (fun i j k => T i j k) x u y v z w = T (u - x) (v - y) (w - z) := by
  simp only [delta, square, map_sub, AddMonoidHom.sub_apply]
  abel

theorem extract_noisy (T : X →+ Y →+ Z →+ A) (a : X → Y → A) (b : X → Z → A)
    (c : Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta (fun i j k => T i j k + faces a b c i j k) x u y v z w =
      T (u - x) (v - y) (w - z) := by
  rw [delta_add (fun i j k => T i j k) (faces a b c), faces_vanish, add_zero, extract_triple]

end SolvableDescentAndGrunwaldSystems
