module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

abbrev Lattice (r : ℕ) := Fin r → ℤ

/-- GL lifts of exterior weights. The scalar line is retained. -/
def exteriorWeights (n k : ℕ) : Multiset (Lattice n) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).val.map
    fun s i => if i ∈ s then 1 else 0

def axisWeights (r : ℕ) : Multiset (Lattice r) :=
  (Finset.univ : Finset (Fin r × Bool)).val.map fun p i =>
    if i = p.1 then (if p.2 then 1 else -1) else 0

/-- Twice the spin weights, to avoid fractions. -/
def spinWeights (r : ℕ) : Multiset (Lattice r) :=
  (Finset.univ : Finset (Fin r → Bool)).val.map fun b i => if b i then -1 else 1

/-- The last sign enforces the chosen parity. -/
def halfWeights (r : ℕ) (s : Bool) : Multiset (Lattice (r+1)) :=
  (Finset.univ : Finset (Fin r → Bool)).val.map fun b =>
    Fin.cons (if s then -(∏ i, if b i then -1 else (1 : ℤ))
      else ∏ i, if b i then -1 else (1 : ℤ)) (fun i => if b i then -1 else 1)

theorem exterior_count (n k : ℕ) : (exteriorWeights n k).card = n.choose k := by
  simp [exteriorWeights]

theorem axis_count (r : ℕ) : (axisWeights r).card = 2 * r := by
  simp [axisWeights, Nat.mul_comm]

theorem spin_count (r : ℕ) : (spinWeights r).card = 2 ^ r := by
  simp [spinWeights]

theorem half_count (r : ℕ) (s : Bool) : (halfWeights r s).card = 2 ^ r := by
  simp [halfWeights]

theorem exterior_cocharacter {n k : ℕ} (i : Fin n) {w : Lattice n}
    (hw : w ∈ exteriorWeights n k) : (w i = 0 ∨ w i = 1) ∧ (∑ j, w j) = k := by
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hw
  have hc := (Finset.mem_powersetCard.mp (show s ∈ Finset.univ.powersetCard k from hs)).2
  constructor
  · by_cases h : i ∈ s <;> simp [h]
  · simp [hc]

theorem axis_cocharacter {r : ℕ} {w : Lattice r} (hw : w ∈ axisWeights r) :
    (∑ j, w j) + 1 = 0 ∨ (∑ j, w j) + 1 = 2 := by
  obtain ⟨⟨i,b⟩, _, rfl⟩ := Multiset.mem_map.mp hw
  cases b <;> norm_num

theorem spin_cocharacter {r : ℕ} (i : Fin r) {w : Lattice r} (hw : w ∈ spinWeights r) :
    w i + 1 = 0 ∨ w i + 1 = 2 := by
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hw
  cases h : b i <;> norm_num [h]

theorem half_cocharacter {r : ℕ} (s : Bool) (i : Fin r) {w : Lattice (r+1)}
    (hw : w ∈ halfWeights r s) : w i.succ + 1 = 0 ∨ w i.succ + 1 = 2 := by
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hw
  simp only [Fin.cons_succ]
  split <;> norm_num

def tensorWeights {L : Type} [Add L] (u v : Multiset L) : Multiset L :=
  (u ×ˢ v).map fun z => z.1 + z.2

theorem tensor_card {L : Type} [Add L] (u v : Multiset L) :
    (tensorWeights u v).card = u.card * v.card := by simp [tensorWeights]

def tensorPower {L : Type} [AddZeroClass L] (u : Multiset L) : ℕ → Multiset L
  | 0 => {0}
  | k + 1 => tensorWeights (tensorPower u k) u

theorem power_card {L : Type} [AddZeroClass L] (u : Multiset L) (k : ℕ) :
    (tensorPower u k).card = u.card ^ k := by
  induction k with
  | zero => simp [tensorPower]
  | succ k ih => rw [tensorPower, tensor_card, ih, pow_succ]

/-- Characters for a product of groups use independent coordinates. -/
theorem independent_products {L M : Type} [Zero L] [Zero M]
    (u : Multiset L) (v : Multiset M) :
    (0,0) ∈ u ×ˢ v ↔ 0 ∈ u ∧ 0 ∈ v := Multiset.mem_product

end MumfordTateCycleLifting
