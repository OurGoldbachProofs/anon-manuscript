module
public import LorentzianMatroidExpansion.MasonIndepExchange
public import Mathlib.Combinatorics.Matroid.Closure

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [DecidableEq I] {M : Matroid I} {s : Multiset (Option I)}

/-- Two extendible elements belong to one parallel class in the contraction
exactly when adjoining either element gives the same closed set. -/
def extensionClass (M : Matroid I) (s : Multiset (Option I)) (i : I) : Set I :=
  M.closure (insert i (↑(selected s) : Set I))

theorem Eligible.extension_outside {i : I} (hi : Eligible M (some i ::ₘ s)) :
    i ∈ M.E \ M.closure (↑(selected s) : Set I) := by
  obtain ⟨hs,hn,h⟩ := (eligible_some i).mp hi
  exact (hs.2.insert_indep_iff_of_notMem hn).mp h

theorem Eligible.extension_inside {i : I} (hi : Eligible M (some i ::ₘ s)) :
    i ∈ extensionClass M s i :=
  M.mem_closure_of_mem (Set.mem_insert _ _) ((eligible_some i).mp hi).2.2.subset_ground

theorem eligible_pair (i j : I) :
    Eligible M (some i ::ₘ some j ::ₘ s) ↔
    Eligible M (some i ::ₘ s) ∧ Eligible M (some j ::ₘ s) ∧
      extensionClass M s i ≠ extensionClass M s j := by
  constructor
  · intro h
    have hi : Eligible M (some i ::ₘ s) := by
      rw [Multiset.cons_swap] at h
      exact h.tail
    refine ⟨hi, h.tail, fun he => ?_⟩
    have hx := hi.extension_inside
    rw [he] at hx
    have ho := h.extension_outside
    rw [selected_some, coe_insert] at ho
    exact ho.2 hx
  · rintro ⟨hi,hj,hdiff⟩
    have hout := hi.extension_outside
    have hn : i ∉ M.closure (insert j (↑(selected s) : Set I)) :=
      fun h => hdiff (Matroid.closure_insert_congr ⟨h, hout.2⟩)
    have hp := (((eligible_some j).mp hj).2.2.notMem_closure_iff hout.1).mp hn
    rw [eligible_some, selected_some, coe_insert]
    exact ⟨hj, by simpa using hp.2, hp.1⟩

variable [Fintype I]

open scoped Classical in
def extensions (M : Matroid I) (s : Multiset (Option I)) : Finset I :=
  univ.filter (fun i => Eligible M (some i ::ₘ s))

theorem mem_extensions {i : I} :
    i ∈ extensions M s ↔ Eligible M (some i ::ₘ s) := by
  simp [extensions]

theorem extensions_disjoint (M : Matroid I) (s : Multiset (Option I)) :
    Disjoint (extensions M s) (selected s) := by
  apply disjoint_left.mpr
  intro i hi
  exact ((eligible_some i).mp (mem_extensions.mp hi)).2.1

theorem extension_bound (hs : Eligible M s) (hd : Fintype.card I ≤ s.card + 2) :
    (extensions M s).card ≤ s.count none + 2 := by
  have hu := card_le_univ (extensions M s ∪ selected s)
  rw [card_union_of_disjoint (extensions_disjoint M s)] at hu
  have ht := selected_card hs
  omega

end LorentzianMatroidExpansion
