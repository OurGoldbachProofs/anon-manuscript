import SolvableDescentAndGrunwaldSystems.SdgLinearity
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {X Y Z G H : Type*} [CommGroup G] [CommGroup H]

def gridProduct (a : G) (b : X → G) (c : Y → G) (d : Z → G) (i : X) (j : Y) (k : Z) : G :=
  a * b i * c j * d k

theorem lift_product (π : H →* G) (a : H) (b : X → H) (c : Y → H) (d : Z → H)
    (i : X) (j : Y) (k : Z) :
    π (gridProduct a b c d i j k) =
      gridProduct (π a) (π ∘ b) (π ∘ c) (π ∘ d) i j k := by
  simp [gridProduct]

theorem lift_from_edges (π : H →* G) (a : G) (b : X → G) (c : Y → G) (d : Z → G)
    (ha : ∃ e, π e = a) (hb : ∀ i, ∃ t, π t = b i)
    (hc : ∀ j, ∃ t, π t = c j) (hd : ∀ k, ∃ t, π t = d k) :
    ∃ e l m n, ∀ i j k, π (gridProduct e l m n i j k) = gridProduct a b c d i j k := by
  obtain ⟨e, he⟩ := ha
  choose l hl using hb
  choose m hm using hc
  choose n hn using hd
  exact ⟨e,l,m,n,fun i j k => by simp [gridProduct,he,hl,hm,hn]⟩

end SolvableDescentAndGrunwaldSystems
