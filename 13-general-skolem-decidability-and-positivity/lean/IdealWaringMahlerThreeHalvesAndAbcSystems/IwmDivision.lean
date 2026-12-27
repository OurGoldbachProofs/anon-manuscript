module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

def quo (u v k : ℕ) := u ^ k / v ^ k

def gap (u v k : ℕ) := v ^ k - u ^ k % v ^ k

def Good (u v k : ℕ) : Prop := u ^ k % v ^ k + quo u v k ≤ v ^ k

theorem gap_spec {u v k : ℕ} (hv : 0 < v) :
    0 < gap u v k ∧ gap u v k + u ^ k = (quo u v k + 1) * v ^ k := by
  have ht := Nat.mod_lt (u ^ k) (pow_pos hv k)
  unfold gap quo
  rw [add_mul, one_mul, mul_comm (_ / _)]
  have := Nat.div_add_mod (u ^ k) (v ^ k)
  omega

theorem good_iff {u v k : ℕ} (hv : 0 < v) :
    Good u v k ↔ quo u v k ≤ gap u v k := by
  have := Nat.mod_lt (u ^ k) (pow_pos hv k)
  unfold Good gap
  omega

theorem quo_pos {u v k : ℕ} (hv : 0 < v) (hu : v ≤ u) : 0 < quo u v k :=
  Nat.div_pos (Nat.pow_le_pow_left hu k) (pow_pos hv k)

theorem gap_product {u v k : ℕ} (hv : 0 < v) (bad : ¬ Good u v k) :
    gap u v k * (quo u v k + 1) + 1 ≤ quo u v k ^ 2 := by
  have h := lt_of_not_ge (mt (good_iff hv).mpr bad)
  nlinarith only [Nat.mul_le_mul_right (quo u v k + 1) (show gap u v k + 1 ≤ quo u v k from h)]

end Iwm
