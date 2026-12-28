import SolvableDescentAndGrunwaldSystems.SdgWangClass
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

theorem special_exponent (k : ℕ) :
    (16 : ℕ) ^ (2^k) = 2 ^ (4 * 2^k) := by rw [pow_mul]; rfl

theorem wang_dyadic (k a : ℕ) : wangClass (4 * 2^k) a = 0 ↔ Even a :=
  (wang_zero (by positivity) a).trans (even_iff_two_dvd.symm)

theorem full_at_two_excluded (k a : ℕ) (h : Odd a) :
    wangClass (4 * 2^k) a ≠ 0 :=
  fun he => (Nat.not_even_iff_odd.mpr h) ((wang_dyadic k a).mp he)

theorem order_eight_table :
    ∀ a : Fin 8, wangClass 4 a.val = if a.val % 2 = 0 then 0 else 4 := by
  decide

end SolvableDescentAndGrunwaldSystems
