import ListEdgeColoringPfaffianAndBurnsideSystems.LecFamilyValuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Chain

variable {V H K : Type} [Fintype V] [DecidableEq V] [Group H] [Fintype H]
    [Group K] [Fintype K] {c : Rounds V} {r : H →* Equiv.Perm V}

def held (r : H →* Equiv.Perm V) : Finset V :=
  Finset.univ.filter fun i => ∀ g, r g i = i

@[simp] theorem mem {i : V} : i ∈ held r ↔ ∀ g, r g i = i := by simp [held]

theorem parity (hc : ∀ g, Rounds.rename (r g) c = c) :
    (held r).card = 0 ∨ (held r).card % 2 = 1 := by
  by_cases h : (held r).Nonempty
  · right
    obtain ⟨t, ht⟩ := h
    have eq : ∑ _i ∈ (held r).erase t, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun i _ => c.mate t i) (fun _ _ => by decide) ?_ ?_
        (fun i _ => c.mate_twice t i)
      · intro i hi _ he
        exact (Finset.mem_erase.mp hi).1 ((c.mate_self t i).mp he)
      intro i hi
      obtain ⟨ne,hf⟩ := Finset.mem_erase.mp hi
      refine Finset.mem_erase.mpr ⟨?_, mem.mpr fun g => ?_⟩
      · intro he
        have := c.mate_twice t i
        rw [he, (c.mate_self t t).mpr rfl] at this
        exact ne this.symm
      rw [← Rounds.mate_natural (hc g), mem.mp ht g, mem.mp hf g]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff_even] at eq
    obtain ⟨a, ha⟩ := eq
    have := Finset.card_erase_add_one ht
    omega
  left
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]

theorem grow (hc : ∀ g, Rounds.rename (r g) c = c) {x : V} (hx : x ∉ held r)
    (s : K →* Equiv.Perm V) (hs : ∀ k, ∃ g, s k = r g) (hk : ∀ k, s k x = x) :
    2 * (held r).card + 1 ≤ (held s).card := by
  obtain ⟨g, hg⟩ := not_forall.mp (mt mem.mpr hx)
  have hdis : Disjoint (insert x (held r)) ((held r).image (c.row x)) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi'
    rcases Finset.mem_insert.mp hi with he|he
    · exact hx (((c.row x).injective (he.trans (c.diag x).symm)) ▸ hj)
    exact Rounds.moved_colour (hc g) hg (mem.mp hj g) (mem.mp he g)
  have sub : insert x (held r) ∪ (held r).image (c.row x) ⊆ held s := by
    intro i hi
    apply mem.mpr
    intro k
    obtain ⟨h,he⟩ := hs k
    rcases Finset.mem_union.mp hi with h1|h2
    · rcases Finset.mem_insert.mp h1 with rfl|hi'
      · exact hk _
      rw [he, mem.mp hi' h]
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h2
    rw [he, ← (Rounds.fixed_iff _ _).mp (hc h), ← he, hk, he, mem.mp hj h]
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_insert_of_notMem hx,
    Finset.card_image_of_injective _ (c.row x).injective] at h
  omega

end Chain

end Lec
