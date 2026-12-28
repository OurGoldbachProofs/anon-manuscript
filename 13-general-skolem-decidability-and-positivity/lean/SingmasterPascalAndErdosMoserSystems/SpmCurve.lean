module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- The integral cross-multiplied equation. -/
def curveEq (k l : ℕ) (x y : ℂ) : Prop :=
  (l.factorial : ℂ) * (descPochhammer ℂ k).eval x =
  (k.factorial : ℂ) * (descPochhammer ℂ l).eval y

theorem curve_nat (k l n m : ℕ) :
    curveEq k l n m ↔ n.choose k = m.choose l := by
  unfold curveEq
  simp only [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc]
  rw [mul_comm (l.factorial : ℂ), mul_right_inj' (show (k.factorial : ℂ) * l.factorial ≠ 0 by exact_mod_cast (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos l)).ne')]
  exact Nat.cast_inj

theorem curve_swap (k l : ℕ) (x y : ℂ) : curveEq k l x y ↔ curveEq l k y x := eq_comm

theorem reflect_eval (k : ℕ) (x : ℂ) :
    (descPochhammer ℂ k).eval (k - 1 - x) =
      (-1 : ℂ)^k * (descPochhammer ℂ k).eval x := by
  rw [descPochhammer_eval_eq_ascPochhammer,
    show (k : ℂ) - 1 - x - k + 1 = -x by ring,
    ascPochhammer_eval_neg_eq_descPochhammer]

theorem reflect_even {k l : ℕ} (hk : Even k) (x y : ℂ) :
    curveEq k l (k - 1 - x) y ↔ curveEq k l x y := by
  simp [curveEq, reflect_eval, hk.neg_one_pow]

theorem reflect_twice (k : ℕ) (x : ℂ) : k - 1 - (k - 1 - x) = x := by ring

end Spm
