import SolvableDescentAndGrunwaldSystems.SdgSymbolSum
import SolvableDescentAndGrunwaldSystems.SdgBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {I X Y Z A B P Q R : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [AddCommGroup A] [AddCommGroup B]

theorem noisy_symbols (s : Finset I) (c : I → A →+ B) (T : I → X →+ Y →+ Z →+ A)
    (p : P → X) (q : Q → Y) (r : R → Z) (a : P → Q → B) (b : P → R → B)
    (d : Q → R → B) (x u : P) (y v : Q) (z w : R) :
    delta (fun i j k => symbolSum s c T (p i) (q j) (r k) + faces a b d i j k) x u y v z w =
      symbolSum s c T (p u-p x) (q v-q y) (r w-r z) := by
  rw [delta_add _ (faces a b d),faces_vanish,add_zero]
  exact extract_symbols s c T _ _ _ _ _ _

theorem symbol_class (s : Finset I) (c : I → A →+ B) (T : I → X →+ Y →+ Z →+ A)
    (f : X → Y → Z → B) (x : X) (y : Y) (z : Z) :
    (∀ u v w, delta f x u y v z w = symbolSum s c T (u-x) (v-y) (w-z)) ↔
    ∃ a b d, (fun i j k => f i j k - symbolSum s c T i j k) = faces a b d := by
  simp only [← same_variation _ _ x y z, extract_symbols]

end SolvableDescentAndGrunwaldSystems
