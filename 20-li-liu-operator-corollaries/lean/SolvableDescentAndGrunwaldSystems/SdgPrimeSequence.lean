import SolvableDescentAndGrunwaldSystems.SdgAdaptive
import SolvableDescentAndGrunwaldSystems.SdgTileBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

theorem sequence_window (gate : List ℕ → ℕ → Prop) (B T : ℕ)
    (he : ∀ L, L.length < T → history (allowedPrime gate B) L → stepEstimate gate B L) :
    ∃ L, L.length = T ∧ history (allowedPrime gate B) L := by
  induction T with
  | zero => exact ⟨[],rfl,by intro a p b h; simp at h⟩
  | succ n ih =>
    obtain ⟨L,hl,h⟩ := ih (fun l hlt => he l (Nat.lt_succ_of_lt hlt))
    obtain ⟨p,hp⟩ := history_extend gate B L h (he L (by omega) h)
    exact ⟨p::L,by simp [hl],hp⟩

theorem sequence_tile {T : Type} [Fintype T] [DecidableEq T]
    (gate : List ℕ → ℕ → Prop) (B n : ℕ)
    (paint : List ℕ → Fin (trialCount (Fintype.card T) n) → T)
    (he : ∀ L, L.length < trialCount (Fintype.card T) n →
      history (allowedPrime gate B) L → stepEstimate gate B L) :
    ∃ L t, L.length = trialCount (Fintype.card T) n ∧ history (allowedPrime gate B) L ∧
      n ≤ (Finset.univ.filter (fun i => paint L i = t)).card := by
  obtain ⟨L,hL,h⟩ := sequence_window gate B _ he
  obtain ⟨t,ht⟩ := tile_filled n (paint L)
  exact ⟨L,t,hL,h,ht⟩

end SolvableDescentAndGrunwaldSystems
