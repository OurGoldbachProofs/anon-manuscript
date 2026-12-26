import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Weighted sums over the four independent translations of the long blocks. -/

namespace GraphMatroidZenith

open Finset AddAction

variable {G X : Type*} [AddGroup G] [Fintype G] [Fintype X]

theorem latinByOrbit (act : G → X → X) (w : X → ℤ) (N : ℤ)
    (hz : ∀ x, act 0 x = x) (ha : ∀ g h x, act (g + h) x = act g (act h x))
    (hw : ∀ g x, w (act g x) = w x)
    (hall : ∀ x, ∀ S : AddSubgroup G, (∀ g, g ∈ S ↔ act g x = x) →
      ∀ n, n * Nat.card S = Fintype.card G → N ∣ (n : ℤ) * w x) :
    N ∣ ∑ x, w x := by
  classical
  let : AddAction G X := { vadd := act, zero_vadd := hz, add_vadd := ha }
  let := Fintype.ofFinite (AddAction.orbitRel.Quotient G X)
  let e := AddAction.selfEquivSigmaOrbits G X
  let v := fun i : (Σ t : AddAction.orbitRel.Quotient G X,
      ↥(AddAction.orbit G t.out)) => w i.2.val
  rw [Fintype.sum_equiv e w v (fun _ => rfl), Fintype.sum_sigma]
  apply dvd_sum
  intro t _
  have hv : ∑ i : AddAction.orbit G t.out, v ⟨t,i⟩ =
      (Fintype.card (AddAction.orbit G t.out) : ℤ) * w t.out := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_congr rfl
    rintro ⟨y,h⟩ _
    obtain ⟨g,rfl⟩ := h
    exact hw _ _
  rw [hv]
  apply hall _ (AddAction.stabilizer G t.out) (fun _ => AddAction.mem_stabilizer_iff)
  rw [Nat.card_eq_fintype_card]
  exact AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup G _

end GraphMatroidZenith
