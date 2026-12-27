module
public import LorentzianMatroidExpansion.MasonIndep

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [DecidableEq I] {M : Matroid I} {s t : Multiset (Option I)}

/-- Forget the homogenizing variable. -/
def selected (s : Multiset (Option I)) : Finset I := (s.filterMap id).toFinset

theorem mem_selected (x : I) : x ∈ selected s ↔ some x ∈ s := by
  simp [selected, Multiset.mem_filterMap]

theorem selected_some (i : I) (s : Multiset (Option I)) :
    selected (some i ::ₘ s) = insert i (selected s) := by
  simp [selected, Multiset.filterMap_cons_some id (some i) s rfl]

theorem selected_card (hs : Eligible M s) :
    (selected s).card + s.count none = s.card := by
  rw [selected, Multiset.toFinset_card_of_nodup hs.1]
  clear hs
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    cases a with
    | none =>
      rw [Multiset.filterMap_cons_none none s (f := id) rfl]
      simp [← Nat.add_assoc, ih]
    | some x =>
      rw [Multiset.filterMap_cons_some id (some x) s rfl]
      simp [Nat.add_right_comm _ 1, ih]

theorem eligible_none : Eligible M (none ::ₘ s) ↔ Eligible M s := by
  unfold Eligible
  rw [Multiset.filterMap_cons_none none s (f := id) rfl]

theorem eligible_some (i : I) :
    Eligible M (some i ::ₘ s) ↔ Eligible M s ∧ i ∉ selected s ∧
      M.Indep (insert i (↑(selected s) : Set I)) := by
  unfold Eligible selected
  rw [Multiset.filterMap_cons_some id (some i) s rfl, Multiset.nodup_cons,
    Multiset.toFinset_cons, coe_insert, Multiset.mem_toFinset]
  exact ⟨fun h => ⟨⟨h.1.2,h.2.subset (Set.subset_insert _ _)⟩, h.1.1, h.2⟩,
    fun h => ⟨⟨h.2.1,h.1.1⟩, h.2.2⟩⟩

theorem Eligible.tail {i : Option I} (h : Eligible M (i ::ₘ s)) : Eligible M s := by
  cases i with
  | none => exact eligible_none.mp h
  | some x => exact ((eligible_some x).mp h).1

theorem Eligible.augment (hs : Eligible M s) (ht : Eligible M t)
    (h : (selected s).card < (selected t).card) :
    ∃ j : I, s.count (some j) < t.count (some j) ∧ Eligible M (some j ::ₘ s) := by
  have e : (↑(selected s) : Set I).encard < (↑(selected t) : Set I).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast h
  obtain ⟨j, ⟨jt,js⟩, hi⟩ := hs.2.exists_insert_of_encard_lt ht.2 e
  refine ⟨j, ?_, (eligible_some j).mpr ⟨hs, js, hi⟩⟩
  rw [Multiset.count_eq_zero.mpr (mt (mem_selected j).mpr js)]
  exact Multiset.count_pos.mpr ((mem_selected j).mp jt)

theorem indepTable_exchange (M : Matroid I) (d : ℕ) : MConvex d (indepTable M) := by
  intro s t i hs ht h₁ h₂ _
  have vs := ((indepTable_pos M _).mp h₁).tail
  have vt := (indepTable_pos M _).mp h₂
  by_cases e : s.count none < t.count none
  · exact ⟨none, e, (indepTable_pos M _).mpr (eligible_none.mpr vs)⟩
  have small : (selected s).card < (selected t).card := by
    have cs := selected_card vs
    have ct := selected_card vt
    omega
  obtain ⟨j,hj,h⟩ := vs.augment vt small
  exact ⟨some j, hj, (indepTable_pos M _).mpr h⟩

end LorentzianMatroidExpansion
