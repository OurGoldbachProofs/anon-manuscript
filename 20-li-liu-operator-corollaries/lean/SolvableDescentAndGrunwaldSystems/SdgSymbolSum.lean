import SolvableDescentAndGrunwaldSystems.SdgTrilinear
import SolvableDescentAndGrunwaldSystems.SdgOrientation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {I X Y Z A B : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [AddCommGroup A] [AddCommGroup B]

def symbolSum (s : Finset I) (c : I → A →+ B) (T : I → X →+ Y →+ Z →+ A)
    (x : X) (y : Y) (z : Z) := ∑ i ∈ s, c i (T i x y z)

theorem extract_symbols (s : Finset I) (c : I → A →+ B) (T : I → X →+ Y →+ Z →+ A)
    (x u : X) (y v : Y) (z w : Z) :
    delta (symbolSum s c T) x u y v z w = symbolSum s c T (u-x) (v-y) (w-z) := by
  unfold symbolSum
  rw [delta_sum s (fun i l j k => c i (T i l j k))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [delta_map (c i) (fun l j k => T i l j k),extract_triple]

theorem printed_symbols (s : Finset I) (c : I → A →+ B) (T : I → X →+ Y →+ Z →+ A)
    (x u : X) (y v : Y) (z w : Z) :
    printedCube (symbolSum s c T) x u y v z w = -symbolSum s c T (u-x) (v-y) (w-z) := by
  rw [printed_sign,extract_symbols]

end SolvableDescentAndGrunwaldSystems
