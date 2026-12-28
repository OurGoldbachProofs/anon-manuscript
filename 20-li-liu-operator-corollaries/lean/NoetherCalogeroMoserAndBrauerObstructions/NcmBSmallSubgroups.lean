import NoetherCalogeroMoserAndBrauerObstructions.NcmBTransfer
import Mathlib.GroupTheory.Sylow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Subgroup

variable {G : Type} [Group G]

theorem brauer_cyclic_bicyclic (H : Subgroup G) [IsCyclic H] : IsBicyclicSubgroup H := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := H)
  constructor
  · intro g hg h hh
    exact congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨g,hg⟩ : H) ⟨h,hh⟩)
  refine ⟨x,x, le_antisymm ?_ ((Subgroup.closure_le H).mpr (Set.pair_subset_iff.mpr ⟨x.2,x.2⟩))⟩
  intro g hg
  obtain ⟨n,hn⟩ := mem_zpowers_iff.mp (hx ⟨g,hg⟩)
  have h : (x.val)^n = g := congrArg Subtype.val hn
  rw [← h]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) n

theorem brauer_four_bicyclic [Finite G] (H : Subgroup G) (hh : Nat.card H = 4) :
    IsBicyclicSubgroup H := by
  constructor
  · intro g hg h hh'
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := H) hh
    exact congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨g,hg⟩ : H) ⟨h,hh'⟩)
  obtain ⟨x,hx⟩ := (ne_bot_iff_exists_ne_one (H := H)).mp (by
    rw [Ne, ← Subgroup.card_eq_one, hh]
    decide)
  let A := zpowers x.val
  have hA : A ≤ H := zpowers_le.mpr x.property
  have ha : Nat.card A ≠ 1 := by
    intro h
    have hmem : x.val ∈ A := mem_zpowers _
    rw [Subgroup.card_eq_one.mp h, mem_bot] at hmem
    exact hx (Subtype.ext hmem)
  by_cases e : H ≤ A
  · exact ⟨x,x,le_antisymm (e.trans (zpowers_le.mpr (Subgroup.subset_closure (by simp))))
      ((Subgroup.closure_le H).mpr (Set.pair_subset_iff.mpr ⟨x.2,x.2⟩))⟩
  obtain ⟨y,hy,hny⟩ := Set.not_subset.mp (show ¬ (H : Set G) ⊆ A from e)
  let B := Subgroup.closure {x.val, y}
  have hB : B ≤ H := (Subgroup.closure_le H).mpr (Set.pair_subset_iff.mpr ⟨x.2,hy⟩)
  have hab : A ≤ B := zpowers_le.mpr (Subgroup.subset_closure (by simp))
  have hlt : Nat.card A < Nat.card B := by
    by_contra! h
    apply hny
    rw [eq_of_le_of_card_ge hab h]
    exact Subgroup.subset_closure (by simp)
  have hdiv := card_dvd_of_le hB
  rw [hh] at hdiv
  have hp : 0 < Nat.card A := Nat.card_pos
  have hbig : 4 ≤ Nat.card B := by
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hdiv
    interval_cases k <;> norm_num only at he <;> omega
  exact ⟨x,y,(eq_of_le_of_card_ge hB (hh ▸ hbig)).symm⟩

end NoetherCalogeroMoserAndBrauerObstructions
