import CaccettaHaggkvistFlagAlgebraSystems.ChcCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Simple digraphs are relations with no loops. Parallel arcs cannot be encoded. -/
structure Digraph (V : Type) where
  arc : V → V → Prop
  simple : Loopless arc

variable {V : Type} {A : V → V → Prop}

theorem oriented_pairs (ho : Oriented A) (s : Finset V) :
    2 * CSS.mass A s s + s.card ≤ s.card * s.card := by
  classical
  let B := fun x y => A y x
  have h : ∀ x ∈ s, (localOut A s x).card + (localOut B s x).card + 1 ≤ s.card := by
    intro x hx
    have hh : Disjoint (localOut A s x) (localOut B s x) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => ho (mem_localOut.mp h1).2 (mem_localOut.mp h2).2
    have he : localOut A s x ∪ localOut B s x ⊂ s := by
      refine ⟨Finset.union_subset (localOut_subset _ _ _) (localOut_subset _ _ _),fun hs => ?_⟩
      rcases Finset.mem_union.mp (hs hx) with h | h <;>
        exact ho.loopless x (mem_localOut.mp h).2
    rw [← Finset.card_union_of_disjoint hh]
    exact Finset.card_lt_card he
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, Nat.cast_id, nsmul_eq_mul, Nat.cast_id, mul_one] at hsum
  rw [two_mul, CSS.mass_flip A s s] -- both copies now count heads
  have he : CSS.mass B s s = CSS.mass A s s := (CSS.mass_flip A s s).symm
  change CSS.mass A s s + CSS.mass B s s + s.card ≤ s.card * s.card at hsum
  change CSS.mass B s s + CSS.mass B s s + s.card ≤ s.card * s.card
  exact (congrArg (fun n => n + CSS.mass B s s + s.card) he).trans_le hsum

variable [Fintype V] [Nonempty V]

theorem digon (hd : Fintype.card V ≤ 2 * delta A) :
    ∃ x y, A x y ∧ A y x := by
  by_contra! h
  have ho : Oriented A := fun _ _ e => h _ _ e
  have hp := oriented_pairs ho Finset.univ
  rw [Finset.card_univ] at hp
  have hm : Fintype.card V * delta A ≤ CSS.mass A Finset.univ Finset.univ := by
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun x _ => minOut_delta A x)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at h'
    exact h'
  nlinarith only [hm,hp,Fintype.card_pos (α := V),Nat.mul_le_mul_left (Fintype.card V) hd]

theorem radius_two (hd : Fintype.card V ≤ 2 * delta A) : Short A 2 := by
  obtain ⟨_,_,e,e'⟩ := digon hd
  exact IndTwo.pair_return le_rfl e e'

end Chc
