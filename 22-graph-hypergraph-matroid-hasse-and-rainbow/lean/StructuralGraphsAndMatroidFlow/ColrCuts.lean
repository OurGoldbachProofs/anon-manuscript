module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {S T A B : Finset V} {v w : V}

/-- No edges leave the specified part of an induced graph. -/
def Shut (G : SimpleGraph V) (S A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ S, G.Adj x y → y ∈ A

def Solid (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ A ⊆ S, A.Nonempty → Shut G S A → A = S

lemma solid_univ [Fintype V] (h : G.Connected) : Solid G univ := by
  intro A _ hn hc
  obtain ⟨a, ha⟩ := hn
  apply eq_univ_of_forall
  intro v
  have r := (reachable_iff_reflTransGen a v).mp (h a v)
  induction r with
  | refl => exact ha
  | tail _ h' ih => exact hc _ ih _ (mem_univ _) h'

lemma Shut.other (h : Shut G S A) : Shut G S (S \ A) := by
  intro x hx y hy hxy
  exact mem_sdiff.mpr ⟨hy, fun hy' => (mem_sdiff.mp hx).2
    (h _ hy' _ (mem_sdiff.mp hx).1 hxy.symm)⟩

lemma split_of_not_solid (h : ¬ Solid G S) :
    ∃ A ⊆ S, A.Nonempty ∧ Shut G S A ∧ (S \ A).Nonempty := by
  unfold Solid at h
  push Not at h
  obtain ⟨A, hA, hn, hc, hne⟩ := h
  exact ⟨A, hA, hn, hc, sdiff_nonempty.mpr (fun h' => hne (Subset.antisymm hA h'))⟩

lemma split_away (h : ¬ Solid G S)  :
    ∃ A ⊆ S, A.Nonempty ∧ Shut G S A ∧ w ∉ A := by
  obtain ⟨A, hA, hn, hc, hn'⟩ := split_of_not_solid h
  by_cases ha : w ∈ A
  · exact ⟨S \ A, sdiff_subset, hn', hc.other, fun hh => (mem_sdiff.mp hh).2 ha⟩
  exact ⟨A, hA, hn, hc, ha⟩

/-- An end part attached through a single vertex, minimal under inclusion. -/
def EndPart (G : SimpleGraph V) (S A : Finset V) (w : V) : Prop :=
  w ∈ S ∧ A ⊆ S.erase w ∧ A.Nonempty ∧ Shut G (S.erase w) A ∧
  ∀ B ⊂ A, B.Nonempty → ∀ u ∈ A, u ∉ B → ¬ Shut G (S.erase u) B

lemma end_part_exists (hs : w ∈ S) (hA : A ⊆ S.erase w) (hn : A.Nonempty)
    (hc : Shut G (S.erase w) A) : ∃ B ⊆ A, ∃ u ∈ insert w A, EndPart G S B u := by
  let ts := A.powerset.filter fun B => B.Nonempty ∧
    ∃ u ∈ insert w A, u ∉ B ∧ Shut G (S.erase u) B
  have ha : A ∈ ts := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), hn,
    w, mem_insert_self .., fun h => (mem_erase.mp (hA h)).1 rfl, hc⟩
  obtain ⟨B, hb, hmin⟩ := ts.exists_min_image card ⟨A, ha⟩
  obtain ⟨hba, hbn, u, hu, hu', hbc⟩ := mem_filter.mp hb
  have hsub := mem_powerset.mp hba
  have huw : insert w A ⊆ S := insert_subset hs (hA.trans (erase_subset ..))
  refine ⟨B, hsub, u, hu, huw hu, ?_, hbn, hbc, ?_⟩
  · intro a ha'
    exact mem_erase.mpr ⟨fun he => hu' (he ▸ ha'), (mem_erase.mp (hA (hsub ha'))).2⟩
  intro C hcb hcn z hz hz' hcc
  exact (card_lt_card hcb).not_ge (hmin C (mem_filter.mpr
    ⟨mem_powerset.mpr (hcb.1.trans hsub), hcn, z, mem_insert_of_mem (hsub hz), hz', hcc⟩))

lemma EndPart.remove (h : EndPart G S A w) (hs : Solid G S) (hv : v ∈ A) :
    Solid G (S.erase v) := by
  obtain ⟨hw, ha, _, hc, hmin⟩ := h
  by_contra he
  obtain ⟨B, hb, hn, hbc, hwb⟩ := split_away (w := w) he
  have disj : ∀ u ∈ B, u ∉ A := by
    intro u hu hu'
    have hlt : A ∩ B ⊂ A := ⟨inter_subset_left, fun hh =>
      (mem_erase.mp (hb (mem_inter.mp (hh hv)).2)).1 rfl⟩
    apply hmin _ hlt ⟨u, mem_inter.mpr ⟨hu', hu⟩⟩ v hv
      (fun hh => (mem_erase.mp (hb (mem_inter.mp hh).2)).1 rfl)
    intro x hx y hy hxy
    have hy' := hbc x (mem_inter.mp hx).2 y hy hxy
    exact mem_inter.mpr ⟨hc x (mem_inter.mp hx).1 y
      (mem_erase.mpr ⟨fun eq => hwb (eq ▸ hy'), (mem_erase.mp hy).2⟩) hxy, hy'⟩
  have eq := hs B (hb.trans (erase_subset ..)) hn (by
    intro x hx y hy hxy
    by_cases he' : y = v
    · subst y
      exact (disj x hx (hc v hv x (mem_erase.mpr
        ⟨fun h' => hwb (h' ▸ hx), (mem_erase.mp (hb hx)).2⟩) hxy.symm)).elim
    exact hbc x hx y (mem_erase.mpr ⟨he', hy⟩) hxy)
  exact hwb (eq.symm ▸ hw)

lemma EndPart.restrict (h : EndPart G S A w) (hv : v ∈ S) (hvw : v ≠ w)
    (hv' : v ∉ A) : EndPart G (S.erase v) A w := by
  obtain ⟨hw, ha, hn, hc, hmin⟩ := h
  refine ⟨mem_erase.mpr ⟨hvw.symm, hw⟩, ?_, hn, ?_, ?_⟩
  · intro u hu
    exact mem_erase.mpr ⟨(mem_erase.mp (ha hu)).1, mem_erase.mpr
      ⟨fun he => hv' (he ▸ hu), (mem_erase.mp (ha hu)).2⟩⟩
  · intro x hx y hy hxy
    exact hc x hx y (mem_erase.mpr
      ⟨(mem_erase.mp hy).1, (mem_erase.mp (mem_erase.mp hy).2).2⟩) hxy
  intro B hb hbn u hu hu' hbc
  apply hmin B hb hbn u hu hu'
  intro x hx y hy hxy
  have hne : y ≠ v := by
    intro he
    subst y
    exact hv' (hc x (hb.1 hx) v (mem_erase.mpr ⟨hvw, hv⟩) hxy)
  exact hbc x hx y (mem_erase.mpr
    ⟨(mem_erase.mp hy).1, mem_erase.mpr ⟨hne, (mem_erase.mp hy).2⟩⟩) hxy

lemma EndPart.neighbor [Fintype V] (h : EndPart G (univ.erase v) A w)
    (h2 : ∀ u, Solid G (univ.erase u)) : ∃ a ∈ A, G.Adj v a := by
  obtain ⟨hw, ha, hn, hc, _⟩ := h
  by_contra! h'
  have he := h2 w A (ha.trans (erase_subset_erase w (erase_subset ..))) hn (by
    intro x hx y hy hxy
    have hyv : y ≠ v := fun he => h' x hx (he ▸ hxy.symm)
    exact hc x hx y (mem_erase.mpr
      ⟨(mem_erase.mp hy).1, mem_erase.mpr ⟨hyv, mem_univ _⟩⟩) hxy)
  have hv : v ∈ A := he.symm ▸ mem_erase.mpr ⟨(mem_erase.mp hw).1.symm, mem_univ _⟩
  exact (mem_erase.mp (mem_erase.mp (ha hv)).2).1 rfl

end StructuralGraphsAndMatroidFlow
