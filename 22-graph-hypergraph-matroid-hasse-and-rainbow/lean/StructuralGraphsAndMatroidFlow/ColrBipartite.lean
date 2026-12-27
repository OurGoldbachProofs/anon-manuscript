module

public import StructuralGraphsAndMatroidFlow.ColrKernel

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

variable {E A B : Type*}

/-- The edges sharing one specified endpoint form a fiber. -/
def FiberBound (l : E → A) (s : Finset E) (d : ℕ) : Prop :=
  ∀ x, (s.filter fun e => l e = x).card ≤ d

lemma FiberBound.mono {l : E → A} {s t : Finset E} {d : ℕ}
    (h : FiberBound l s d) (ht : t ⊆ s) : FiberBound l t d :=
  fun x => (card_le_card (filter_subset_filter _ ht)).trans (h x)

lemma missing_at {l : E → A} {s : Finset E} {e : E} {d : ℕ} (c : E → ℕ)
    (he : e ∉ s) (h : FiberBound l (insert e s) d) :
    ∃ a < d, ∀ f ∈ s, l f = l e → c f ≠ a := by
  let t := s.filter fun f => l f = l e
  have ht : t.card < d := by
    have hh := h (l e)
    rw [filter_insert, ite_eq_left rfl, card_insert_of_notMem (fun he' =>
      he (mem_filter.mp he').1)] at hh
    exact hh
  obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card
    (show (t.image c).card < (range d).card by rw [card_range]; exact card_image_le.trans_lt ht)
  exact ⟨a, mem_range.mp ha, fun f hf hl heq => ha' (mem_image.mpr
    ⟨f, mem_filter.mpr ⟨hf, hl⟩, heq⟩)⟩

lemma insert_rank {l : E → A} {s : Finset E} {e : E} {a : ℕ} {c : E → ℕ}
    (h : StrictRanks l c s) (hm : ∀ f ∈ s, l f = l e → c f ≠ a) :
    StrictRanks l (fun f => if f = e then a else c f) (insert e s) := by
  intro x hx y hy hxy heq
  dsimp only at heq
  split at heq <;> split at heq
  · exact Eq.trans (by assumption : x = e) (by assumption : y = e).symm
  · subst x
    exact (hm _ (mem_of_mem_insert_of_ne hy (by assumption)) hxy.symm heq.symm).elim
  · subst y
    exact (hm _ (mem_of_mem_insert_of_ne hx (by assumption)) hxy heq).elim
  exact h x (mem_of_mem_insert_of_ne hx (by assumption)) y
    (mem_of_mem_insert_of_ne hy (by assumption)) hxy heq

lemma switch_rank {l : E → A} {s : Finset E} {c c' : E → ℕ}
    (h : StrictRanks l c s) (P : A → Prop) (a b : ℕ)
    (hc : ∀ f ∈ s, c' f = if P (l f) then Equiv.swap a b (c f) else c f) :
    StrictRanks l c' s := by
  intro x hx y hy hxy heq
  apply h x hx y hy hxy
  rw [hc x hx, hc y hy, hxy] at heq
  split at heq
  · exact (Equiv.swap a b).injective heq
  exact heq

/-- Directed alternating reachability gives a color switch on only one component. -/
lemma bipartite_switch {l : E → A} {r : E → B} {s : Finset E} {e : E} {c : E → ℕ}
    {d a b : ℕ} (hl : StrictRanks l c s) (hr : StrictRanks r c s) (hc : ∀ f ∈ s, c f < d)
    (ha : a < d) (hb : b < d) (hla : ∀ f ∈ s, l f = l e → c f ≠ a)
    (hrb : ∀ f ∈ s, r f = r e → c f ≠ b) :
    ∃ c' : E → ℕ, StrictRanks l c' s ∧ StrictRanks r c' s ∧ (∀ f ∈ s, c' f < d) ∧
      (∀ f ∈ s, l f = l e → c' f ≠ b) ∧ (∀ f ∈ s, r f = r e → c' f ≠ b) := by
  let arc : A ⊕ B → A ⊕ B → Prop := fun x y =>
    ∃ f ∈ s, (c f = b ∧ x = .inl (l f) ∧ y = .inr (r f)) ∨
      (c f = a ∧ x = .inr (r f) ∧ y = .inl (l f))
  let R := Relation.ReflTransGen arc (.inl (l e))
  have end_ne : ¬ R (.inr (r e)) := by
    intro h
    rcases h.cases_tail with h | ⟨_, _, f, hf, h | h⟩
    · cases h
    · exact hrb f hf (Sum.inr.inj h.2.2).symm h.1
    · cases h.2.2
  have equiv : ∀ f ∈ s, c f = a ∨ c f = b → (R (.inl (l f)) ↔ R (.inr (r f))) := by
    intro f hf h
    rcases h with h | h
    · refine ⟨?_, fun h' => h'.tail ⟨f, hf, Or.inr ⟨h, rfl, rfl⟩⟩⟩
      intro h'
      rcases h'.cases_tail with eq | ⟨x, hx, g, hg, hg' | hg'⟩
      · exact (hla f hf (Sum.inl.inj eq) h).elim
      · cases hg'.2.2
      have eq := hl f hf g hg (Sum.inl.inj hg'.2.2) (h.trans hg'.1.symm)
      rwa [hg'.2.1, ← eq] at hx
    refine ⟨fun h' => h'.tail ⟨f, hf, Or.inl ⟨h, rfl, rfl⟩⟩, ?_⟩
    intro h'
    rcases h'.cases_tail with eq | ⟨x, hx, g, hg, hg' | hg'⟩
    · cases eq
    · have eq := hr f hf g hg (Sum.inr.inj hg'.2.2) (h.trans hg'.1.symm)
      rwa [hg'.2.1, ← eq] at hx
    cases hg'.2.2
  let c' : E → ℕ := fun f => if R (.inl (l f)) then Equiv.swap a b (c f) else c f
  have hright : ∀ f ∈ s, c' f = if R (.inr (r f)) then Equiv.swap a b (c f) else c f := by
    intro f hf
    by_cases h : c f = a ∨ c f = b
    · simp only [c', equiv f hf h]
    push Not at h
    simp [c', Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  refine ⟨c', switch_rank hl (fun x => R (.inl x)) a b (fun _ _ => rfl),
    switch_rank hr (fun y => R (.inr y)) a b hright, ?_, ?_, ?_⟩
  · intro f hf
    simp only [c', Equiv.swap_apply_def]
    split_ifs <;> first | exact ha | exact hb | exact hc f hf
  · intro f hf hfe
    simp only [c', hfe, ite_eq_left (show R (.inl (l e)) from .refl)]
    exact fun h' => hla f hf hfe ((Equiv.swap_apply_eq_iff.mp h').trans
      (Equiv.swap_apply_right a b))
  intro f hf hfe
  rw [hright f hf, hfe, ite_eq_right end_ne]
  exact hrb f hf hfe

/-- König's edge coloring theorem for finite bipartite multigraphs. -/
theorem bipartite_edge_coloring (l : E → A) (r : E → B) (s : Finset E) (d : ℕ)
    (hl : FiberBound l s d) (hr : FiberBound r s d) :
    ∃ c : E → ℕ, StrictRanks l c s ∧ StrictRanks r c s ∧ ∀ e ∈ s, c e < d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [StrictRanks], by simp [StrictRanks], by simp⟩
  | @insert e s he ih =>
    obtain ⟨c, hcl, hcr, hc⟩ := ih (hl.mono (subset_insert ..)) (hr.mono (subset_insert ..))
    obtain ⟨a, ha, hla⟩ := missing_at c he hl
    obtain ⟨b, hb, hrb⟩ := missing_at c he hr
    obtain ⟨c', hl', hr', hc', hml, hmr⟩ := bipartite_switch hcl hcr hc ha hb hla hrb
    refine ⟨fun f => if f = e then b else c' f, insert_rank hl' hml, insert_rank hr' hmr, ?_⟩
    intro f hf
    dsimp only
    split
    · exact hb
    exact hc' f (mem_of_mem_insert_of_ne hf (by assumption))

end StructuralGraphsAndMatroidFlow
