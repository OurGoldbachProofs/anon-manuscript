import CaccettaHaggkvistFlagAlgebraSystems.ChcTransAtom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Finite rooted expansion by double counting (Hamidoune, arXiv:0902.1680,
Theorem 5(i)). No prohibition on antiparallel arcs is needed. -/

namespace Moser

variable {V : Type} [Fintype V] {A : V → V → Prop}

theorem out_le_in_somewhere (v : V) (R : V → V → Prop) :
    ∃ x, (out R x).card ≤ (out (fun y z => R z y) x).card := by
  classical
  by_contra h
  have hlt : (∑ x, (out (fun y z => R z y) x).card) < ∑ x, (out R x).card :=
    Finset.sum_lt_sum_of_nonempty ⟨v, Finset.mem_univ v⟩
      fun x _ => Nat.lt_of_not_ge fun hx => h ⟨x, hx⟩
  have heq : (∑ x, (out R x).card) = ∑ x, (out (fun y z => R z y) x).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
      (s := Finset.univ) (t := Finset.univ)
  exact (Nat.ne_of_lt hlt) heq.symm

/-- An arc is retained when its head belongs to the minimizing set of its tail. -/
def retained (A : V → V → Prop) (K : V → Finset V) (x y : V) : Prop :=
  A x y ∧ y ∈ K x

theorem count_boundary {x : V} {K : V → Finset V} (hk : ∀ y, Rooted A y (K y))
    (hh : ∀ y, retained A K y x → y ∈ boundary A (K x))
    (hc : (out (retained A K) x).card ≤ (out (fun y z => retained A K z y) x).card) :
    (out A x).card ≤ (boundary A (K x)).card := by
  classical
  let T := out (fun y z => retained A K z y) x
  have hdis : Disjoint (out A x \ K x) T := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy ht
    exact (hk y).2 x (mem_out.mp ht).2 (mem_out.mp (Finset.mem_sdiff.mp hy).1)
  have sub : (out A x \ K x) ∪ T ⊆ boundary A (K x) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hm | hm
    · obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hm
      exact mem_boundary.mpr ⟨hn, x, (hk x).1, mem_out.mp ha⟩
    · exact hh y ((mem_out (A := fun z w => retained A K w z) (x := x)).mp hm)
  have he : out (retained A K) x = out A x ∩ K x := by
    ext y
    rw [mem_out, Finset.mem_inter, mem_out]
    rfl
  rw [he] at hc
  calc
    _ = (out A x \ K x).card + (out A x ∩ K x).card :=
      (Finset.card_sdiff_add_card_inter _ _).symm
    _ ≤ (out A x \ K x).card + T.card := Nat.add_le_add_left hc _
    _ = _ := (Finset.card_union_of_disjoint hdis).symm
    _ ≤ _ := Finset.card_le_card sub

theorem expansion (hL : Loopless A) (hT : VertexTransitive A)
    {v : V} {S : Finset V} (hS : Rooted A v S) :
    (out A v).card ≤ (boundary A S).card := by
  obtain ⟨m, b, K, hk, hmin⟩ := uniform_minimizers hL hT v
  obtain ⟨x, hc⟩ := out_le_in_somewhere v (retained A K)
  have h := count_boundary (fun y => (hk y).1)
    (fun _ he => incoming_hits_boundary hk hmin he.1 he.2) hc
  rw [hT.regular v x, (hk x).2.2] at h
  exact h.trans (hmin v S hS).1

theorem image_growth (hL : Loopless A) (hT : VertexTransitive A)
    {v : V} {S : Finset V} (hS : Rooted A v S) :
    S.card + (out A v).card ≤ (step A S).card := by
  rw [card_step]
  exact Nat.add_le_add_left (expansion hL hT hS) _

end Moser

end Chc
