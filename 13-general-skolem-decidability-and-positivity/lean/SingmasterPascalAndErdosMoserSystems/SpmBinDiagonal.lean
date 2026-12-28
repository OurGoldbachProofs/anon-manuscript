module

public import SingmasterPascalAndErdosMoserSystems.SpmBinRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Clearing both adjacent-entry ratios at once. -/
theorem diagonal_balance (n k : ℕ) :
    n.choose (k + 1) * ((n + 1) * (k + 1)) =
    (n + 1).choose k * ((n - k) * (n + 1 - k)) := by
  calc
    _ = n.choose (k + 1) * (k + 1) * (n + 1) := by ring
    _ = n.choose k * (n + 1) * (n - k) := by rw [Nat.choose_succ_right_eq]; ring
    _ = _ := by rw [Nat.choose_mul_succ_eq]; ring

theorem diagonal_iff {n k : ℕ} (h : k ≤ n) :
    n.choose (k + 1) = (n + 1).choose k ↔
    (n - k) * (n + 1 - k) = (n + 1) * (k + 1) := by
  have a := diagonal_balance n k
  constructor
  · intro e
    rw [e] at a
    exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) a.symm
  · intro e
    rw [e] at a
    exact Nat.eq_of_mul_eq_mul_right (by positivity) a

theorem adjacent_iff {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (n - 1).choose k = n.choose (k - 1) ↔ (n - k) * (n - k + 1) = n * k := by
  obtain _ | n := n
  · omega
  obtain _ | k := k
  · omega
  simpa only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
    show n + 1 - k = n - k + 1 by omega] using
      (diagonal_iff (n := n) (k := k) (by omega))

end Spm
