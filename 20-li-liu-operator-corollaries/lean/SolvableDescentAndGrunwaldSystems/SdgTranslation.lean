import SolvableDescentAndGrunwaldSystems.SdgAdjacent
import SolvableDescentAndGrunwaldSystems.SdgLinearity
import SolvableDescentAndGrunwaldSystems.SdgFaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {A : Type*} [AddCommGroup A] {m n r : ℕ}

theorem adjacent_translate (f : Fin (m+1) → Fin (n+1) → Fin (r+1) → A) (a : A) :
    adjacent (fun i j k => f i j k - a) = adjacent f := by
  funext i j k
  unfold adjacent
  rw [delta_sub f (fun _ _ _ => a), omit_left (fun _ _ => a), sub_zero]

theorem adjacent_faces (f : Fin (m+1) → Fin (n+1) → Fin (r+1) → A)
    (a : Fin (m+1) → Fin (n+1) → A) (b : Fin (m+1) → Fin (r+1) → A)
    (c : Fin (n+1) → Fin (r+1) → A) :
    adjacent (fun i j k => f i j k + faces a b c i j k) = adjacent f := by
  funext i j k
  unfold adjacent
  rw [delta_add f (faces a b c), faces_vanish, add_zero]

end SolvableDescentAndGrunwaldSystems
