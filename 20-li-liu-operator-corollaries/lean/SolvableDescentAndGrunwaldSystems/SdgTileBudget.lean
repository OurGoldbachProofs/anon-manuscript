import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Pigeonhole

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Stop at the first full tile. The last selection may fill any color. -/
def trialCount (colors cells : ℕ) := colors * (cells-1) + 1

theorem tile_filled {T : Type*} [Fintype T] [DecidableEq T] (n : ℕ)
    (paint : Fin (trialCount (Fintype.card T) n) → T) :
    ∃ t, n ≤ (Finset.univ.filter (fun i => paint i = t)).card := by
  obtain ⟨t,_,ht⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (f := paint) (n := n-1)
    (fun i _ => Finset.mem_univ _) (by
      change Fintype.card T * (n-1) < Fintype.card (Fin (trialCount (Fintype.card T) n))
      rw [Fintype.card_fin]
      exact Nat.lt_succ_self _)
  exact ⟨t,by omega⟩

theorem total_prime_budget (colors k m : ℕ) :
    1 + trialCount colors (k*m) = colors * (k*m-1) + 2 := by
  unfold trialCount
  omega

end SolvableDescentAndGrunwaldSystems
