module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Strict increase in the row index starts as soon as the column occurs. -/
theorem row_lt {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hlt : m < n) :
    m.choose k < n.choose k := by
  refine lt_of_lt_of_le ?_ (Nat.choose_le_choose k (show m + 1 ≤ n from hlt))
  rw [Nat.choose_succ_left m k hk]
  have := Nat.choose_pos (show k - 1 ≤ m by omega)
  omega

theorem row_unique {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (h : m.choose k = n.choose k) : m = n := by
  rcases lt_trichotomy m n with less | eq | more
  · exact False.elim ((row_lt hk hm less).ne h)
  · exact eq
  · exact False.elim ((row_lt hk hn more).ne h.symm)

/-- Strict increase within the closed left half of one row. -/
theorem column_lt {n k l : ℕ} (hkl : k < l) (hl : 2 * l ≤ n) :
    n.choose k < n.choose l := by
  induction l with
  | zero => omega
  | succ i ih =>
    have step : n.choose i < n.choose (i + 1) := by
      apply Nat.lt_of_mul_lt_mul_right (a := i + 1)
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    rcases eq_or_lt_of_le (show k ≤ i by omega) with rfl | h
    · exact step
    · exact lt_trans (ih h (by omega)) step

theorem first_column_le {n k : ℕ} (hk : 0 < k) (hl : 2 * k ≤ n) :
    n ≤ n.choose k := by
  rcases eq_or_lt_of_le (show 1 ≤ k from hk) with rfl | h
  · simp
  · simpa using (column_lt h hl).le

theorem entry_bounds {n k : ℕ} (h : 1 < n.choose k) :
    0 < k ∧ k < n ∧ n ≤ n.choose k := by
  have hkn := Nat.choose_ne_zero_iff.mp (show n.choose k ≠ 0 by omega)
  have ht := mt Nat.choose_eq_one_iff.mpr (show n.choose k ≠ 1 by omega)
  refine ⟨by omega, by omega, ?_⟩
  by_cases hl : 2 * k ≤ n
  · exact first_column_le (by omega) hl
  · rw [← Nat.choose_symm hkn]
    exact first_column_le (by omega) (by omega)

end Spm
