import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- A uniform power bound for the Ramsey binomial. -/
theorem choose_offset_bound (a k : ℕ) : (k + a).choose k ≤ (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_eq_add_one (k + a)]
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k + 1)
    rw [← Nat.add_one_mul_choose_eq, pow_succ]
    have h : k + a + 1 ≤ (a + 1) * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      omega
    exact (Nat.mul_le_mul h ih).trans_eq (by ring)

/-- For independence number at least three the additive slack is at most
one. The strict Ramsey threshold absorbs it completely. -/
theorem choose_offset_sharp {a : ℕ} (ha : 3 ≤ a) (k : ℕ) :
    (k + a).choose k ≤ a ^ k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · simp [hk, Nat.add_comm]
    rw [Nat.succ_add, Nat.succ_eq_add_one (k + a)]
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k + 1)
    rw [← Nat.add_one_mul_choose_eq, pow_succ]
    have h : k + 2 ≤ a * k := by
      have := Nat.mul_le_mul_right k ha
      omega
    have step : a ^ k * (k + 1) + a ≤ a ^ k * (a * k) := by
      calc
        _ ≤ a ^ k * (k + 1) + a ^ k := Nat.add_le_add_left (Nat.le_self_pow hk a) _
        _ = a ^ k * (k + 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h
    calc
      _ ≤ (k + a + 1) * (a ^ k + 1) := Nat.mul_le_mul_left _ ih
      _ = (a ^ k * (k + 1) + a) + (a ^ k * a + k + 1) := by ring
      _ ≤ a ^ k * (a * k) + (a ^ k * a + k + 1) := Nat.add_le_add_right step _
      _ = _ := by ring

end Ehb
