import SolvableDescentAndGrunwaldSystems.SdgLinearity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {A X Y Z I J K : Type*} [AddCommGroup A]

theorem delta_reindex (f : X → Y → Z → A) (a : I → X) (b : J → Y) (c : K → Z)
    (i u : I) (j v : J) (k w : K) :
    delta (fun l m n => f (a l) (b m) (c n)) i u j v k w =
      delta f (a i) (a u) (b j) (b v) (c k) (c w) := by
  simp only [delta, square]

theorem swap_axes (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta (fun j i k => f i j k) y v x u z w = delta f x u y v z w := by
  simp only [delta, square]
  abel

theorem cycle_axes (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta (fun k i j => f i j k) z w x u y v = delta f x u y v z w := by
  simp only [delta, square]
  abel

end SolvableDescentAndGrunwaldSystems
