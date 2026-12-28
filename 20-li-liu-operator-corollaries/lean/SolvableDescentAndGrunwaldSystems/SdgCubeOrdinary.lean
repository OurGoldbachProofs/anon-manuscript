import SolvableDescentAndGrunwaldSystems.SdgBinaryCube
import SolvableDescentAndGrunwaldSystems.SdgLocalReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {X Y Z : Type*}

theorem forced_corner (f : X → Y → Z → ZMod 2)
    (x u : X) (y v : Y) (z w : Z) (h : delta f x u y v z w ≠ 0) (t : ZMod 2) :
    ∃ i ∈ ({x,u} : Set X), ∃ j ∈ ({y,v} : Set Y), ∃ l ∈ ({z,w} : Set Z), f i j l = t := by
  by_contra! hn
  have hs : ∀ a b : ZMod 2, a ≠ t → b ≠ t → a=b :=
    (show ∀ c a b : ZMod 2, a ≠ c → b ≠ c → a=b by decide) t
  have hc (i : X) (hi : i ∈ ({x,u} : Set X)) (j : Y) (hj : j ∈ ({y,v} : Set Y)) :
      f i j w = f i j z := hs _ _ (hn i hi j hj w (by simp)) (hn i hi j hj z (by simp))
  apply h
  simp only [delta,square,hc u (by simp) y (by simp),hc u (by simp) v (by simp),
    hc x (by simp) y (by simp),hc x (by simp) v (by simp),sub_self]

end SolvableDescentAndGrunwaldSystems
