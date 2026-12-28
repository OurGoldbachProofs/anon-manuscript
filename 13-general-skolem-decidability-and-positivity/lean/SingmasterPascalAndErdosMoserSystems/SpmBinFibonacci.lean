module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- The positive Cassini sign for the two odd neighbours of F_(2i+2). -/
theorem fib_odd_cassini (i : ℕ) :
    Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) = Nat.fib (2 * i + 2) ^ 2 + 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega,
      show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by omega,
      show 2 * (i + 1) + 2 = 2 * i + 2 + 2 by omega]
    rw [Nat.fib_add_two (n := 2 * i + 3), Nat.fib_add_two (n := 2 * i + 2),
      Nat.fib_add_two (n := 2 * i + 1)]
    rw [Nat.fib_add_two (n := 2 * i + 1)] at ih
    nlinarith only [ih]

def lindRow (i : ℕ) := Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3)
def lindColumn (i : ℕ) := Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2)
def lindValue (i : ℕ) := (lindRow i - 1).choose (lindColumn i)

theorem lind_sum (i : ℕ) : lindRow i = lindColumn i + Nat.fib (2 * i + 2) ^ 2 := by
  rw [lindRow, lindColumn, Nat.fib_add_two (n := 2 * i + 1)]
  ring

theorem lind_quadratic (i : ℕ) :
    (lindRow i - lindColumn i) * (lindRow i - lindColumn i + 1) =
    lindRow i * lindColumn i := by
  have h : lindRow i - lindColumn i = Nat.fib (2 * i + 2) ^ 2 := by
    rw [lind_sum, Nat.add_sub_cancel_left]
  rw [h, ← fib_odd_cassini, lindRow, lindColumn]
  ring

theorem lind_bounds {i : ℕ} (hi : 1 ≤ i) :
    6 ≤ lindColumn i ∧ 2 * lindColumn i + 3 ≤ lindRow i := by
  have h1 : 2 ≤ Nat.fib (2 * i + 1) :=
    le_trans (show 2 ≤ Nat.fib 3 by decide) (Nat.fib_mono (by omega))
  have h2 : 3 ≤ Nat.fib (2 * i + 2) :=
    le_trans (show 3 ≤ Nat.fib 4 by decide) (Nat.fib_mono (by omega))
  have h3 := Nat.fib_lt_fib_succ (show 2 ≤ 2 * i + 1 by omega)
  rw [lind_sum, lindColumn]
  exact ⟨Nat.mul_le_mul h1 h2, by nlinarith only [h2, h3]⟩

end Spm
