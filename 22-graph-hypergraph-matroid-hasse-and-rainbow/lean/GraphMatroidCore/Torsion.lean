import GraphMatroidCore.Orbit
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace GraphMatroid
open AddSubgroup

def torsion (G : Type*) [AddCommGroup G] (p : ℕ) : AddSubgroup G where
  carrier := {x | p • x = 0}
  zero_mem' := smul_zero p
  add_mem' := by
    intro a b ha hb
    change p • a = 0 at ha
    change p • b = 0 at hb
    change p • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {x} h => show p • (-x) = 0 by rw [smul_neg, show p • x = 0 from h, neg_zero]

variable {G : Type*} [AddCommGroup G] [Finite G] {p e : ℕ}

theorem cyclicUpper [IsAddCyclic G] (hp : 0 < p) :
    Nat.card (torsion G p) ≤ p := by
  classical
  let _ := Fintype.ofFinite G
  have h := IsAddCyclic.card_nsmul_eq_zero_le (α := G) hp
  change Nat.card {x : G // p • x = 0} ≤ p
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h

theorem torsionInside [IsAddCyclic G] (hp : p.Prime)
    (K : AddSubgroup G) (hK : p ∣ Nat.card K) :
    torsion G p ≤ K ∧ Nat.card (torsion G p) = p := by
  classical
  let _ := Fintype.ofFinite K
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card] at hK
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card p hK
  have ho : addOrderOf (a : G) = p := (addOrderOf_coe a).trans ha
  have hi : zmultiples (a : G) ≤ torsion G p := by
    rw [zmultiples_le]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
  have hc : Nat.card (zmultiples (a : G)) = p := (Nat.card_zmultiples _).trans ho
  have eq := eq_of_le_of_card_ge hi ((cyclicUpper hp.pos).trans_eq hc.symm)
  rw [← eq, hc]
  exact ⟨zmultiples_le.mpr a.property, rfl⟩

theorem torsionMinimal [IsAddCyclic G] (hp : p.Prime) (hg : Nat.card G = p ^ e)
    (K : AddSubgroup G) (hne : K ≠ ⊥) : torsion G p ≤ K := by
  have h := K.card_addSubgroup_dvd_card
  rw [hg] at h
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp h
  cases k with
  | zero => exact (hne (card_eq_one.mp (by simpa using hk))).elim
  | succ k =>
    apply (torsionInside hp K _).1
    rw [hk, pow_succ]
    exact dvd_mul_left _ _

theorem torsionCard [IsAddCyclic G] (hp : p.Prime) (hg : Nat.card G = p ^ (e + 1)) :
    Nat.card (torsion G p) = p := by
  apply (torsionInside hp (⊤ : AddSubgroup G) _).2
  rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, hg, pow_succ]
  exact dvd_mul_left _ _

end GraphMatroid
