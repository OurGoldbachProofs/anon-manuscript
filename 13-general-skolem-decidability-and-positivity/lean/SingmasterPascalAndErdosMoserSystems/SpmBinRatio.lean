module

public import SingmasterPascalAndErdosMoserSystems.SpmBinRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Compare two updates a' = a p / q and b' = b r / s without division. -/
theorem ratio_strict {a b a' b' p q r s : ℕ} (ha : a' * q = a * p)
    (hb : b' * s = b * r) (h : a ≤ b) (hp : 0 < b) (hps : p * s < r * q) :
    a' < b' := by
  apply Nat.lt_of_mul_lt_mul_right (a := q * s)
  calc
    _ = a * (p * s) := by rw [← mul_assoc, ha, mul_assoc]
    _ ≤ b * (p * s) := Nat.mul_le_mul_right _ h
    _ < b * (r * q) := Nat.mul_lt_mul_of_pos_left hps hp
    _ = _ := by rw [← mul_assoc, ← hb]; ring

theorem shift_row {m n k l : ℕ} (hmn : m ≤ n) (hlk : l < k) (hkm : k ≤ m)
    (hc : n.choose l ≤ m.choose k) : (n + 1).choose l < (m + 1).choose k := by
  apply ratio_strict (Nat.choose_mul_succ_eq n l).symm
    (Nat.choose_mul_succ_eq m k).symm hc (Nat.choose_pos hkm)
  have a : (m + 1) * l < (n + 1) * k := lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left hlk (Nat.succ_pos m))
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hmn))
  have b : (n + 1) * k ≤ (n + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_sub, Nat.mul_sub, mul_comm (m + 1) (n + 1)]
  omega

theorem shift_column {m n k l : ℕ} (hmn : m ≤ n) (hlk : l < k) (hkm : k + 1 ≤ m)
    (hc : n.choose (l + 1) ≤ m.choose (k + 1)) : n.choose l < m.choose k := by
  apply ratio_strict (Nat.choose_succ_right_eq n l).symm
    (Nat.choose_succ_right_eq m k).symm hc (Nat.choose_pos hkm)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hlk) (by omega))
    (Nat.mul_le_mul_left _ (by omega))

theorem shift_rows {m n k l : ℕ} (hmn : m ≤ n) (hlk : l < k) (hkm : k ≤ m)
    (hc : n.choose l ≤ m.choose k) (d : ℕ) : (n + d).choose l ≤ (m + d).choose k := by
  induction d with
  | zero => exact hc
  | succ d ih => exact (shift_row (by omega) hlk (by omega) ih).le

theorem shift_columns {m n k l e : ℕ} (hmn : m ≤ n) (hlk : l < k) (hkm : k + e + 1 ≤ m)
    (hc : n.choose (l + e + 1) ≤ m.choose (k + e + 1)) : n.choose l < m.choose k := by
  induction e with
  | zero => exact shift_column hmn hlk hkm hc
  | succ e ih =>
    exact ih (by omega) (shift_column hmn (by omega) hkm hc).le

end Spm
