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

variable {E A B C : Type*}

/-- A kernel is independent and every omitted vertex has an arc to a chosen vertex. -/
def IsKernelOn (arc : E → E → Prop) (s k : Finset E) : Prop :=
  k ⊆ s ∧ (∀ e ∈ k, ∀ f ∈ k, ¬ arc e f) ∧
    ∀ e ∈ s, e ∉ k → ∃ f ∈ k, arc e f

def ProperOn (arc : E → E → Prop) (c : E → C) (s : Finset E) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, arc e f → c e ≠ c f

/-- Bondy–Boppana–Siegel. Arcs in both directions are allowed. -/
theorem kernel_list_coloring [Nonempty C] (arc : E → E → Prop) (s : Finset E)
    (hk : ∀ t ⊆ s, ∃ k, IsKernelOn arc t k)
    (L : E → Finset C)
    (hl : ∀ e ∈ s, (s.filter (arc e)).card < (L e).card) :
    ∃ c : E → C, (∀ e ∈ s, c e ∈ L e) ∧ ProperOn arc c s := by
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨fun _ => Classical.arbitrary C, by simp, by simp [ProperOn]⟩
    obtain ⟨a, ha⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hl x hx))
    let t := s.filter (fun y => a ∈ L y)
    obtain ⟨k, hkt, hind, hdom⟩ := hk t (filter_subset ..)
    have hks := hkt.trans (filter_subset _ _)
    have hkn : k.Nonempty := by
      by_cases h : x ∈ k
      · exact ⟨x, h⟩
      obtain ⟨y, hy, _⟩ := hdom x (mem_filter.mpr ⟨hx, ha⟩) h
      exact ⟨y, hy⟩
    let u := s \ k
    have hus : u ⊆ s := sdiff_subset
    have hsize : ∀ e ∈ u, (u.filter (arc e)).card < ((L e).erase a).card := by
      intro e he
      have h := hl e (hus he)
      have hsub : u.filter (arc e) ⊆ s.filter (arc e) := filter_subset_filter _ hus
      by_cases he' : a ∈ L e
      · obtain ⟨y, hy, hey⟩ := hdom e (mem_filter.mpr ⟨hus he, he'⟩) (mem_sdiff.mp he).2
        have hd : (u.filter (arc e)).card < (s.filter (arc e)).card := by
          apply card_lt_card
          exact ⟨hsub, fun h' => (mem_sdiff.mp (mem_filter.mp
            (h' (mem_filter.mpr ⟨hks hy, hey⟩))).1).2 hy⟩
        rw [card_erase_of_mem he']
        omega
      rw [erase_eq_of_notMem he']
      exact lt_of_le_of_lt (card_le_card hsub) h
    obtain ⟨c, hc, hp⟩ := ih u (sdiff_ssubset hks hkn)
      (fun w hw => hk w (hw.trans hus)) (fun e => (L e).erase a) hsize
    refine ⟨fun e => if e ∈ k then a else c e, ?_, ?_⟩
    · intro e he
      dsimp only
      split
      · exact (mem_filter.mp (hkt (by assumption))).2
      · exact (mem_erase.mp (hc e (mem_sdiff.mpr ⟨he, by assumption⟩))).2
    intro e he f hf hef
    dsimp only
    split <;> split
    · exact (hind e (by assumption) f (by assumption) hef).elim
    · exact (mem_erase.mp (hc f (mem_sdiff.mpr ⟨hf, by assumption⟩))).1.symm
    · exact (mem_erase.mp (hc e (mem_sdiff.mpr ⟨he, by assumption⟩))).1
    · exact hp e (mem_sdiff.mpr ⟨he, by assumption⟩) f (mem_sdiff.mpr ⟨hf, by assumption⟩) hef

/-- Edge identities allow parallel contracts with distinct ranks on both sides. -/
def prefers (l : E → A) (r : E → B) (p q : E → ℕ) (e f : E) : Prop :=
  (l e = l f ∧ p e < p f) ∨ (r e = r f ∧ q e < q f)

def StrictRanks (l : E → A) (p : E → ℕ) (s : Finset E) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, l e = l f → p e = p f → e = f

/-- Gale–Shapley by induction on rejected proposals. -/
theorem stable_marriage (l : E → A) (r : E → B) (p q : E → ℕ) (s : Finset E)
    (hl : StrictRanks l p s) (hr : StrictRanks r q s) :
    ∃ k, IsKernelOn (prefers l r p q) s k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let top := s.filter fun e => ∀ f ∈ s, l e = l f → p f ≤ p e
    have hs : top ⊆ s := filter_subset ..
    by_cases h : ∃ e ∈ top, ∃ f ∈ top, r e = r f ∧ q e < q f
    · obtain ⟨e, he, f, hf, her, heq⟩ := h
      have hf' : f ∈ s.erase e :=
        mem_erase.mpr ⟨fun he' => (ne_of_lt heq) (congrArg q he'.symm), hs hf⟩
      have sub := erase_subset e s
      obtain ⟨k, hk, hi, hd⟩ := ih (s.erase e) (erase_ssubset (hs he))
        (fun x hx y hy => hl x (sub hx) y (sub hy)) (fun x hx y hy => hr x (sub hx) y (sub hy))
      refine ⟨k, hk.trans sub, hi, ?_⟩
      intro x hx hx'
      by_cases hxe : x = e
      · subst x
        by_cases hf'' : f ∈ k
        · exact ⟨f, hf'', Or.inr ⟨her, heq⟩⟩
        obtain ⟨y, hy, (⟨hl', hp⟩ | ⟨hr', hq⟩)⟩ := hd f hf' hf''
        · exact (not_lt_of_ge ((mem_filter.mp hf).2 y (sub (hk hy)) hl') hp).elim
        exact ⟨y, hy, Or.inr ⟨her.trans hr', heq.trans hq⟩⟩
      exact hd x (mem_erase.mpr ⟨hxe, hx⟩) hx'
    refine ⟨top, hs, ?_, ?_⟩
    · intro e he f hf hef
      rcases hef with ⟨he', hlt⟩ | hh
      · exact not_lt_of_ge ((mem_filter.mp he).2 f (hs hf) he') hlt
      exact h ⟨e, he, f, hf, hh⟩
    intro e he het
    obtain ⟨f, hf, hmax⟩ := (s.filter (fun f => l e = l f)).exists_max_image p
      ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
    obtain ⟨hfs, hef⟩ := mem_filter.mp hf
    have hft : f ∈ top := mem_filter.mpr
      ⟨hfs, fun y hy hfy => hmax y (mem_filter.mpr ⟨hy, hef.trans hfy⟩)⟩
    refine ⟨f, hft, Or.inl ⟨hef, lt_of_le_of_ne (hmax e (mem_filter.mpr ⟨he, rfl⟩)) ?_⟩⟩
    intro heq
    exact het ((hl e he f hfs hef heq).symm ▸ hft)

/-- Stability implies the selected contracts form an actual matching. -/
theorem stable_isMatching {l : E → A} {r : E → B} {p q : E → ℕ} {s k : Finset E}
    (hl : StrictRanks l p s) (hr : StrictRanks r q s)
    (h : IsKernelOn (prefers l r p q) s k) : Set.InjOn l k ∧ Set.InjOn r k := by
  constructor
  · intro e he f hf hef
    apply hl e (h.1 he) f (h.1 hf) hef
    exact le_antisymm (le_of_not_gt fun h' => h.2.1 f hf e he (.inl ⟨hef.symm, h'⟩))
      (le_of_not_gt fun h' => h.2.1 e he f hf (.inl ⟨hef, h'⟩))
  intro e he f hf hef
  apply hr e (h.1 he) f (h.1 hf) hef
  exact le_antisymm (le_of_not_gt fun h' => h.2.1 f hf e he (.inr ⟨hef.symm, h'⟩))
    (le_of_not_gt fun h' => h.2.1 e he f hf (.inr ⟨hef, h'⟩))

end StructuralGraphsAndMatroidFlow
