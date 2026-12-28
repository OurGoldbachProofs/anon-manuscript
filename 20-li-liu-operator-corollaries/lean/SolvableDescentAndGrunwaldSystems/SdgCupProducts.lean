import SolvableDescentAndGrunwaldSystems.SdgTrilinear
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {R : Type*} [CommRing R]

def cupTwo (a b : R) := a*b
def cupThree (a b c : R) := a*b*c

theorem cup_pair (a b x y : R) : square cupTwo a (a+x) b (b+y) = x*y := by
  unfold square cupTwo
  ring

theorem cup_triple (a b c x y z : R) :
    delta cupThree a (a+x) b (b+y) c (c+z) = x*y*z := by
  unfold delta square cupThree
  ring

theorem cup_triple_translated (a b c : R) (x u y v z w : R) :
    delta (fun i j k => cupThree (a+i) (b+j) (c+k)) x u y v z w = (u-x)*(v-y)*(w-z) := by
  simp only [delta,square,cupThree]
  ring

end SolvableDescentAndGrunwaldSystems
