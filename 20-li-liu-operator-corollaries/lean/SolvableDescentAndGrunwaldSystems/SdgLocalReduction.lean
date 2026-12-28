import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import SolvableDescentAndGrunwaldSystems.SdgLocalPairing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {V I X Y Z A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem redei_reduction (s : Finset V) (t : Finset I) (inv : V → A →+ B)
    (f g : V → X → Y → Z → A) (η : V → A) (ξ : V → I → A)
    (x u : X) (y v : Y) (z w : Z)
    (hf : ∀ l ∈ s, inv l (delta (f l) x u y v z w - η l) = 0)
    (hg : ∀ l ∈ s, inv l (delta (g l) x u y v z w - η l - ∑ i ∈ t, ξ l i) = 0) :
    printedCube (pairing s inv f g) x u y v z w =
      ∑ i ∈ t, ∑ l ∈ s, inv l (ξ l i) := by
  rw [local_primitive_cancel s inv f g η x u y v z w hf, Finset.sum_comm (s := t)]
  refine Finset.sum_congr rfl fun l hl => ?_
  have he := hg l hl
  rw [map_sub,sub_eq_zero,map_sum] at he
  exact he

theorem primitive_independent (s : Finset V) (inv : V → A →+ B)
    (f g η : V → A) (h : ∑ v ∈ s, inv v (f v - g v) = 0) :
    ∑ v ∈ s, inv v (f v - η v) = ∑ v ∈ s, inv v (g v - η v) := by
  simp only [map_sub,Finset.sum_sub_distrib] at h ⊢
  rw [sub_eq_zero.mp h]

end SolvableDescentAndGrunwaldSystems
