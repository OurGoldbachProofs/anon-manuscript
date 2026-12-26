import NumberFieldTwoTorsionV4.Boundary
import NumberFieldTwoTorsionV4.Fibres
import NumberFieldTwoTorsionV4.SharedPrime
import NumberFieldTwoTorsionV4.Shallow
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV4.ExactThresholds

def core : List Nat := [0x5a, 0x6a, 0x9a, 0xaa, 0xf0]

def Covers (x : Nat) : Prop := ∃ p ∈ core, x &&& p = p

theorem core_pair : ∀ p ∈ core, ∀ q ∈ core, p &&& q ≠ 0 := by decide +kernel

theorem pair (x y : Nat) (hx : Covers x) (hy : Covers y) : x &&& y ≠ 0 := by
  obtain ⟨p,hp,ep⟩ := hx
  obtain ⟨q,hq,eq⟩ := hy
  intro zero
  apply core_pair p hp q hq
  calc
    p &&& q = (x &&& p) &&& (y &&& q) := by rw [ep,eq]
    _ = (x &&& y) &&& (p &&& q) := by ac_rfl
    _ = 0 := by rw [zero,Nat.zero_and]

def blocks (x y z : Nat) : Prop :=
  x &&& y &&& z = 0 ∧ x &&& y ≠ 0 ∧ y &&& z ≠ 0 ∧ x &&& z ≠ 0

theorem seven_triples :
    blocks 0xf0 0x6a 0x9a ∧ blocks 0x6a 0x9a 0xf1 ∧
    blocks 0xaf 0xf0 0x5f ∧ blocks 0x6a 0xf0 0x9a ∧
    blocks 0x9a 0xf0 0x6a ∧ blocks 0x9a 0xf0 0x6a ∧ blocks 0x6a 0xf0 0x9a := by
  unfold blocks
  decide +kernel

theorem split_pair :
    (0x174d : Nat) &&& 0xe8b2 = 0 ∧ (0x174d : Nat) ||| 0xe8b2 = 0xffff := by
  decide +kernel

theorem ramified_triple : blocks 0x3c 0xe7 0xdb := by
  unfold blocks
  decide +kernel

theorem split_seven : (List.range 16).filter (fun i => (0x7074 : Nat).testBit i)
    = [2,4,5,6,12,13,14] := by decide +kernel


def ramified : List Nat := [0x3c,0x5a,0x66]

theorem ramified_pair : ∀ p ∈ ramified, ∀ q ∈ ramified, p &&& q ≠ 0 := by
  decide +kernel

def labels (x : Nat) : Finset Nat :=
  (Finset.range 8).filter (fun i => x.testBit i = true)

theorem half_intersection (C : List Nat)
    (meet : ∀ x ∈ C, ∀ y ∈ C, x &&& y ≠ 0)
    (x y : Nat) (hx : 4 ≤ (labels x).card) (hy : 4 ≤ (labels y).card)
    (classX : (labels x).card = 4 → x ∈ C) (classY : (labels y).card = 4 → y ∈ C) :
    x &&& y ≠ 0 := by
  intro zero
  have dis : Disjoint (labels x) (labels y) := by
    apply Finset.disjoint_left.mpr
    intro i a b
    have e := congrArg (fun n : Nat => n.testBit i) zero
    simp [Nat.testBit_and, (Finset.mem_filter.mp a).2, (Finset.mem_filter.mp b).2] at e
  have bnd := Finset.card_le_card (show labels x ∪ labels y ⊆ Finset.range 8 from
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint dis, Finset.card_range] at bnd
  exact meet _ (classX (by omega)) _ (classY (by omega)) zero

/-- The arithmetic input for an arbitrary family is a size bound and
a classification of the equality case. -/
def Admissible (C : List Nat) (m : Nat) : Prop :=
  4 ≤ (labels m).card ∧ ((labels m).card = 4 → m ∈ C)

theorem eight_pair_lower (C : List Nat) (field : C = core ∨ C = ramified)
    (x y : Nat) (hx : Admissible C x) (hy : Admissible C y) : x &&& y ≠ 0 := by
  apply half_intersection C _ x y hx.1 hy.1 hx.2 hy.2
  rcases field with rfl | rfl
  · exact core_pair
  · exact ramified_pair

def tripleAt (D : Nat) : Nat × Nat × Nat :=
  if D = 4 then (0x6a,0x9a,0xf1)
  else if D = 8 then (0x3c,0xe7,0xdb)
  else if D = 11 then (0xaf,0xf0,0x5f)
  else if D = 3 then (0xf0,0x6a,0x9a)
  else if D = 43 ∨ D = 67 then (0x9a,0xf0,0x6a)
  else (0x6a,0xf0,0x9a)

theorem eight_upper : ∀ d ∈ [3,4,8,11,19,43,67,163],
    blocks (tripleAt d).1 (tripleAt d).2.1 (tripleAt d).2.2 := by
  unfold blocks
  decide +kernel

end NumberFieldTwoTorsionV4.ExactThresholds
