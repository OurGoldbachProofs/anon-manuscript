import SolvableDescentAndGrunwaldSystems.SdgVariation
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {X Y Z A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem delta_add (f g : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta (fun i j k => f i j k + g i j k) x u y v z w =
      delta f x u y v z w + delta g x u y v z w := by
  simp only [delta, square]
  abel

theorem delta_sub (f g : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta (fun i j k => f i j k - g i j k) x u y v z w =
      delta f x u y v z w - delta g x u y v z w := by
  simp only [delta, square]
  abel

theorem delta_map (h : A →+ B) (f : X → Y → Z → A) (x u : X) (y v : Y) (z w : Z) :
    delta (fun i j k => h (f i j k)) x u y v z w = h (delta f x u y v z w) := by
  simp only [delta, square, map_sub]

theorem delta_sum {I : Type*} (s : Finset I) (f : I → X → Y → Z → A)
    (x u : X) (y v : Y) (z w : Z) :
    delta (fun i j k => ∑ r ∈ s, f r i j k) x u y v z w =
      ∑ r ∈ s, delta (f r) x u y v z w := by
  simp only [delta, square, Finset.sum_sub_distrib]

end SolvableDescentAndGrunwaldSystems
