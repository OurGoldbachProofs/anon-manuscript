import ListEdgeColoringPfaffianAndBurnsideSystems.LecNoelGraph

import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Noel



variable {C : Type}

theorem avoid_pair {S : Finset C} (hs : 3 ≤ S.card) (x y : C) :
    ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  classical
  have lt : ({x,y} : Finset C).card < S.card := by
    have h := Finset.card_insert_le x ({y} : Finset C)
    rw [Finset.card_singleton] at h
    omega
  obtain ⟨z, hz, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨z, hz, fun e => hn (Finset.mem_insert.mpr (.inl e)),
    fun e => hn (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr e)))⟩

theorem bad_pairs [DecidableEq C] {A B S : Finset C} (hd : Disjoint A B)
    (hs : S.card = 3) : ((A ∩ S) ×ˢ (B ∩ S)).card ≤ 2 := by
  have h : Disjoint (A ∩ S) (B ∩ S) := hd.mono Finset.inter_subset_left Finset.inter_subset_left
  have hu := Finset.card_le_card (Finset.union_subset (Finset.inter_subset_right (s₁ := A) (s₂ := S))
    (Finset.inter_subset_right (s₁ := B)))
  rw [Finset.card_union_of_disjoint h, hs] at hu
  rw [Finset.card_product]
  have hb : (A ∩ S).card ≤ 3 := by omega
  interval_cases i : (A ∩ S).card <;> omega

theorem terminal_choice {A B : Finset C} (ha : A.card = 3) (hb : B.card = 3)
    (S : Tile → Finset C) (hs : ∀ i, (S i).card = 3) :
    ∃ x ∈ A, ∃ y ∈ B, ∀ i, x = y ∨ x ∉ S i ∨ y ∉ S i := by
  classical
  by_cases hd : Disjoint A B
  · let bad := fun i => (A ∩ S i) ×ˢ (B ∩ S i)
    have le : (Finset.univ.biUnion bad).card ≤ 8 := by
      refine Finset.card_biUnion_le.trans ?_
      have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bad_pairs hd (hs i))
      simpa [Tile, bad] using hu
    have lt : (Finset.univ.biUnion bad).card < (A ×ˢ B).card := by
      rw [Finset.card_product, ha, hb]
      omega
    obtain ⟨⟨x,y⟩, hc, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hc
    refine ⟨x, hx, y, hy, ?_⟩
    intro i
    right
    by_cases h : x ∈ S i
    · right
      intro h'
      exact hne (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hx, h⟩, Finset.mem_inter.mpr ⟨hy, h'⟩⟩⟩)
    exact .inl h
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hd
  exact ⟨x, hx, x, hx', fun _ => .inl rfl⟩

end Lec.Noel
