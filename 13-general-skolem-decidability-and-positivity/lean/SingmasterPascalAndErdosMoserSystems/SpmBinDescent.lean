module

public import SingmasterPascalAndErdosMoserSystems.SpmBinFibonacci

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- The recurrence on the square and the product of two consecutive
Fibonacci numbers, in steps of two. -/
theorem lind_step (i : ℕ) :
    Nat.fib (2 * (i + 1) + 2) ^ 2 =
        5 * Nat.fib (2 * i + 2) ^ 2 + 3 * lindColumn i + 1 ∧
    lindColumn (i + 1) = 3 * Nat.fib (2 * i + 2) ^ 2 + 2 * lindColumn i + 1 := by
  have h := fib_odd_cassini i
  rw [Nat.fib_add_two (n := 2 * i + 1)] at h
  unfold lindColumn
  rw [show 2 * (i + 1) + 2 = 2 * i + 2 + 2 by omega,
    show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega,
    Nat.fib_add_two (n := 2 * i + 2), Nat.fib_add_two (n := 2 * i + 1)]
  constructor <;> nlinarith only [h]

/-- Bounds needed to keep both coordinates of the inverse step positive.
The lower and upper bounds have respective remainders (a-1)(a+4)
and (a-1)^2 in the quadratic equation. -/
theorem descent_bounds {a k : ℕ} (ha : 1 < a) (h : a * (a + 1) = (a + k) * k) :
    3 * a + 2 < 5 * k ∧ 3 * k ≤ 2 * a := by
  constructor
  · by_contra! bad
    have p := Nat.mul_le_mul bad (show 5 * (a + k) ≤ 8 * a + 2 by omega)
    nlinarith only [p, h, ha, Nat.zero_le (a ^ 2)]
  · by_contra! bad
    have p := Nat.mul_le_mul (show 2 * a + 1 ≤ 3 * k by omega)
      (show 5 * a + 1 ≤ 3 * (a + k) by omega)
    nlinarith only [p, h, show 2 ≤ a by omega]

theorem descent_preserves {a k : ℤ} (h : a * (a + 1) = (a + k) * k) :
    let u := 2 * a + 1 - 3 * k
    let v := 5 * k - (3 * a + 2)
    u * (u + 1) = (u + v) * v := by
  dsimp
  linear_combination h

/-- Every nonminimal positive point descends to a smaller positive point. -/
theorem diagonal_descent {a k : ℕ} (ha : 1 < a)
    (h : a * (a + 1) = (a + k) * k) :
    ∃ u v : ℕ, u < a ∧ 0 < v ∧ u * (u + 1) = (u + v) * v ∧
      a = 5 * u + 3 * v + 1 ∧ k = 3 * u + 2 * v + 1 := by
  obtain ⟨l,r⟩ := descent_bounds ha h
  refine ⟨2 * a + 1 - 3 * k, 5 * k - (3 * a + 2), by omega, by omega, ?_,
    by omega, by omega⟩
  have z := descent_preserves (a := (a : ℤ)) (k := k) (by exact_mod_cast h)
  dsimp at z
  zify [show 3 * k ≤ 2 * a + 1 by omega, show 3 * a + 2 ≤ 5 * k by omega]
  exact z

end Spm
