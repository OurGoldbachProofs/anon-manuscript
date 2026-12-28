import SolvableDescentAndGrunwaldSystems.SdgOrientation
import SolvableDescentAndGrunwaldSystems.SdgLinearity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Local primitives are subtracted before summing the invariants. -/
variable {X Y Z A B V : Type*} [AddCommGroup A] [AddCommGroup B]

def pairing (s : Finset V) (inv : V → A →+ B) (f g : V → X → Y → Z → A)
    (i : X) (j : Y) (k : Z) : B :=
  ∑ v ∈ s, inv v (f v i j k - g v i j k)

theorem pairing_variation (s : Finset V) (inv : V → A →+ B) (f g : V → X → Y → Z → A)
    (x u : X) (y v : Y) (z w : Z) :
    delta (pairing s inv f g) x u y v z w =
      ∑ t ∈ s, inv t (delta (f t) x u y v z w - delta (g t) x u y v z w) := by
  unfold pairing
  rw [delta_sum s (fun t i j k => inv t (f t i j k - g t i j k))]
  exact Finset.sum_congr rfl fun t _ => by rw [delta_map, delta_sub]

theorem local_primitive_cancel (s : Finset V) (inv : V → A →+ B)
    (f g : V → X → Y → Z → A) (η : V → A) (x u : X) (y v : Y) (z w : Z)
    (h : ∀ t ∈ s, inv t (delta (f t) x u y v z w - η t) = 0) :
    printedCube (pairing s inv f g) x u y v z w =
      ∑ t ∈ s, inv t (delta (g t) x u y v z w - η t) := by
  rw [printed_sign, pairing_variation, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have he := h t ht
  rw [map_sub, sub_eq_zero] at he
  rw [map_sub, he, neg_sub, map_sub]

end SolvableDescentAndGrunwaldSystems
