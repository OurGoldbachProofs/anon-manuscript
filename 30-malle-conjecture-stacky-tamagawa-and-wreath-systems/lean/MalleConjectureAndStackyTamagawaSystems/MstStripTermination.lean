import MalleConjectureAndStackyTamagawaSystems.MstStripFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem stripStable {c n : ℕ} (h : n.Coprime c) (k : ℕ) : stripFactors c n k = n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stripSuccessor, h.gcd_eq_one, Nat.div_one, ih]

theorem stripCoprime (c n k : ℕ) (hn : 0 < n) (hf : n ≤ k) :
    (stripFactors c n k).Coprime c := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases h : n.Coprime c
    · rw [stripStable h]
      exact h
    have hg := Nat.gcd_pos_of_pos_left c hn
    have hne : Nat.gcd n c ≠ 1 := h
    have hlt := Nat.div_lt_self hn (show 1 < Nat.gcd n c by omega)
    exact ih _ (Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) hg) (by omega)

end MalleConjectureAndStackyTamagawaSystems
