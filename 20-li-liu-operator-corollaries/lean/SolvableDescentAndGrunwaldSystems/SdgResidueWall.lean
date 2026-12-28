import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! A single compatible ray can miss an entire bounded interval. -/
theorem no_small_one_mod (m p : ℕ) (hp : Nat.Prime p) (hle : p ≤ m) :
    ¬ p ≡ 1 [MOD m] := by
  intro he
  have hm : 1 < m := hp.one_lt.trans_le hle
  change p % m = 1 % m at he
  rw [Nat.mod_eq_of_lt hm] at he
  rcases hle.eq_or_lt with h|h
  · rw [h,Nat.mod_self] at he
    contradiction
  · rw [Nat.mod_eq_of_lt h] at he
    exact hp.ne_one he

theorem finite_window_miss (B : ℕ) :
    ∃ m, Nat.Coprime 1 m ∧ ∀ p ≤ B, Nat.Prime p → ¬ p ≡ 1 [MOD m] :=
  ⟨B+2,Nat.coprime_one_left _,fun p hp h => no_small_one_mod _ p h (by omega)⟩

end SolvableDescentAndGrunwaldSystems
