import SolvableDescentAndGrunwaldSystems.SdgCupProducts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {X R : Type*} [CommRing R]

def altSix (f : X → X → X → R) (x y z : X) :=
  f x y z + f y z x + f z x y - f y x z - f x z y - f z y x

theorem diagonal_zero (f : X → X → X → R) (x y z : X)
    (h : x=y ∨ y=z ∨ z=x) : altSix f x y z = 0 := by
  rcases h with rfl|rfl|rfl <;> unfold altSix <;> ring

theorem swap_sign (f : X → X → X → R) (x y z : X) :
    altSix f y x z = - altSix f x y z := by
  unfold altSix
  ring

theorem even_cycle (f : X → X → X → R) (x y z : X) :
    altSix f y z x = altSix f x y z := by
  unfold altSix
  ring

end SolvableDescentAndGrunwaldSystems
