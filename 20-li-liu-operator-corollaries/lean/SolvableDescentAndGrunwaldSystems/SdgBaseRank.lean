import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

def admissibleRank (n : ℕ) := if 3 ∣ n then n+1 else 3

theorem rank_coprime (n : ℕ) : Nat.Coprime (admissibleRank n) n := by
  unfold admissibleRank
  split
  · exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  · exact (Nat.prime_three.coprime_iff_not_dvd).mpr (by assumption)

theorem rank_size {n : ℕ} (hn : 2 ≤ n) : 3 ≤ admissibleRank n := by
  unfold admissibleRank
  split <;> omega

theorem rank_six : admissibleRank 6 = 7 ∧ ¬ Nat.Coprime 3 6 := by decide

end SolvableDescentAndGrunwaldSystems
