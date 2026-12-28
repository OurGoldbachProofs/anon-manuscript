module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem strip_step {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : 0 ≤ x) (hy : x ≤ k) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ k - 1 ∧
      |(descPochhammer ℝ (k+1)).eval x| ≤ k * |(descPochhammer ℝ k).eval y| := by
  by_cases h : x ≤ k - 1
  · refine ⟨x, hx, h, ?_⟩
    rw [descPochhammer_succ_eval, abs_mul, abs_of_nonpos (show x - k ≤ 0 by linarith),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨x-1, by linarith, by linarith, ?_⟩
  rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, abs_mul, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)

/-- The extremum of the normalized falling factorial contracts by at least
the factor k/(k+1) at every step. -/
theorem strip_envelope {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ k - 1) :
    8 * |(descPochhammer ℝ k).eval x| ≤ k.factorial := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    norm_num [descPochhammer_succ_eval, Nat.factorial] at hy ⊢
    rw [abs_of_nonneg hx, abs_of_nonpos (sub_nonpos.mpr hy)]
    nlinarith [sq_nonneg (2*x-1)]
  | succ k hk ih =>
    obtain ⟨y,a,b,c⟩ := strip_step hk hx (by push_cast at hy; linarith)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith only [c, mul_le_mul_of_nonneg_left (ih a b) (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k.factorial]

theorem strip_strict {l : ℕ} (hl : 3 ≤ l) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ l - 1) :
    8 * |(descPochhammer ℝ l).eval x| < l.factorial := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  obtain ⟨y,a,b,c⟩ := strip_step (k := k) (by omega) hx (by push_cast at hy; linarith)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  nlinarith only [c, mul_le_mul_of_nonneg_left (strip_envelope (by omega) a b)
    (Nat.cast_nonneg (α := ℝ) k), show (0 : ℝ) < k.factorial by positivity]

end Spm
