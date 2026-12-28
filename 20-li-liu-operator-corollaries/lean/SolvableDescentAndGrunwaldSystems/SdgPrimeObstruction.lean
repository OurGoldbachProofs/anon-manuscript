import SolvableDescentAndGrunwaldSystems.SdgAdaptive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {gate : List ℕ → ℕ → Prop} {B : ℕ}

theorem history_nodup (L : List ℕ) (h : history (allowedPrime gate B) L) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons p l ih =>
    apply List.nodup_cons.mpr
    exact ⟨(h [] p l rfl).2.2.1, ih fun a q b e => h (p::a) q b (congrArg (p :: ·) e)⟩

theorem history_in_window (L : List ℕ) (h : history (allowedPrime gate B) L) :
    ∀ p ∈ L, p ≤ B ∧ Nat.Prime p := by
  intro p hp
  obtain ⟨a,b,e⟩ := List.append_of_mem hp
  exact ⟨(h a p b e).1,(h a p b e).2.1⟩

theorem history_capacity (L : List ℕ) (h : history (allowedPrime gate B) L) :
    L.length ≤ ((Finset.range (B+1)).filter Nat.Prime).card := by
  rw [← List.toFinset_card_of_nodup (history_nodup L h)]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hl,ht⟩ := history_in_window L h p (List.mem_toFinset.mp hp)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht⟩

end SolvableDescentAndGrunwaldSystems
