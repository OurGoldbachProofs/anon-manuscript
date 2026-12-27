import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalStars

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

variable {A B : Type} [DecidableEq A] [DecidableEq B]
    {X : Finset A} {N : A → Finset B}

theorem hall_on (h : ∀ t ⊆ X, t.card ≤ (t.biUnion N).card) :
    ∃ f : ↥X → B, Function.Injective f ∧ ∀ a, f a ∈ N a.val := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun a : ↥X => N a.val)).mp
  intro t
  have hs : t.image Subtype.val ⊆ X := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  have he : (t.image Subtype.val).biUnion N = t.biUnion (fun a => N a.val) := by
    ext b
    constructor
    · intro hb
      obtain ⟨x, hx, hm⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨a, ha, hm⟩
    intro hb
    obtain ⟨a, ha, hm⟩ := Finset.mem_biUnion.mp hb
    exact Finset.mem_biUnion.mpr ⟨a.val, Finset.mem_image_of_mem _ ha, hm⟩
  have hh := h _ hs
  rw [he, Finset.card_image_of_injective _ Subtype.val_injective] at hh
  exact hh

omit [DecidableEq A] in
theorem small_union (h : ∃ t ⊆ X, t.Nonempty ∧ (t.biUnion N).card ≤ t.card) :
    ∃ t ⊆ X, t.Nonempty ∧ (t.biUnion N).card ≤ t.card ∧
      ∀ u, u ⊂ t → u.Nonempty → u.card < (u.biUnion N).card := by
  let family := X.powerset.filter (fun t => t.Nonempty ∧ (t.biUnion N).card ≤ t.card)
  have ne : family.Nonempty := by
    obtain ⟨t, ht, hb⟩ := h
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, hb⟩⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image family Finset.card ne
  obtain ⟨sub, hn, le⟩ := Finset.mem_filter.mp ht
  have ts := Finset.mem_powerset.mp sub
  refine ⟨t, ts, hn, le, ?_⟩
  intro u hu hne
  by_contra! hbad
  have hu' : u ∈ family := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hu.1.trans ts), hne, hbad⟩
  exact (Finset.card_lt_card hu).not_ge (hmin u hu')

theorem tight_hall (hne : ∀ a ∈ X, (N a).Nonempty)
    (h : ∃ t ⊆ X, t.Nonempty ∧ (t.biUnion N).card ≤ t.card) :
    ∃ t ⊆ X, t.Nonempty ∧ ∃ f : ↥t → B, Function.Injective f ∧
      (∀ a, f a ∈ N a.val) ∧ ∀ b ∈ t.biUnion N, ∃ a, f a = b := by
  obtain ⟨t, ht, htn, hle, hsmall⟩ := small_union h
  have hge : t.card ≤ (t.biUnion N).card := by
    obtain ⟨a, ha⟩ := htn
    by_cases hu : (t.erase a).Nonempty
    · have lt := hsmall _ (Finset.erase_ssubset ha) hu
      have le := Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left N
        (Finset.erase_subset a t))
      have eq := Finset.card_erase_add_one ha
      omega
    obtain ⟨b, hb⟩ := hne a (ht ha)
    have pos : 0 < (t.biUnion N).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_biUnion.mpr ⟨a, ha, hb⟩⟩
    have he := Finset.card_erase_add_one ha
    rw [Finset.not_nonempty_iff_eq_empty.mp hu, Finset.card_empty] at he
    omega
  have hh : ∀ u ⊆ t, u.card ≤ (u.biUnion N).card := by
    intro u hu
    by_cases hn : u.Nonempty
    · by_cases ht' : t ⊆ u
      · rw [Finset.Subset.antisymm hu ht']
        exact hge
      exact (hsmall _ ⟨hu, ht'⟩ hn).le
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨f, fi, fm⟩ := hall_on hh
  have eq : t.attach.image f = t.biUnion N := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_biUnion.mpr ⟨a.val, a.property, fm a⟩
    rw [Finset.card_image_of_injective _ fi, Finset.card_attach]
    exact hle
  refine ⟨t, ht, ?_, f, fi, fm, ?_⟩
  · exact htn
  intro b hb
  rw [← eq] at hb
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hb
  exact ⟨a, ha⟩

end Lec.Galvin
