import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.ArithmeticCounterexamples

/-! Explicit families testing missing hypotheses in height and finiteness statements. -/

def pellStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

def pell (k : ℕ) : ℕ × ℕ := pellStep^[k] (1, 0)

theorem pell_succ (k : ℕ) : pell (k + 1) = pellStep (pell k) := by
  exact Function.iterate_succ_apply' pellStep k (1, 0)

theorem pell_norm (k : ℕ) : (pell k).1 ^ 2 = 1 + 2 * (pell k).2 ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pell_succ]
    simp only [pellStep]
    nlinarith

theorem pell_growth (k : ℕ) : k + 1 ≤ (pell k).1 := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [pell_succ]
    simp only [pellStep]
    omega

theorem pell_distinct : StrictMono fun k => (pell k).1 := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hk := pell_growth k
  rw [pell_succ]
  simp only [pellStep]
  omega

theorem dependent_pair (a n : ℕ) :
    Nat.gcd (a ^ n - 1) ((a ^ 2) ^ n - 1) = a ^ n - 1 := by
  rw [← pow_mul, Nat.mul_comm 2, pow_mul]
  apply Nat.gcd_eq_left
  simpa using Nat.sub_dvd_pow_sub_pow (a ^ n) 1 2

theorem polynomial_origin (a b n : ℕ) :
    Nat.gcd (a ^ n) ((a * b) ^ n) = a ^ n := by
  rw [mul_pow]
  exact Nat.gcd_eq_left (dvd_mul_right _ _)

theorem shift_power (m d : ℕ) : 1 ^ d + (2 ^ m - 1 : ℕ) = 2 ^ m := by
  rw [one_pow]
  have h : 0 < 2 ^ m := by positivity
  omega

/-- A single constant term supports every exponent in a prescribed initial interval. -/
theorem many_exponents (N d : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m → m ≤ N →
      ∃ y : ℕ, 1 < y ∧ y ^ m = 1 ^ d + c := by
  refine ⟨2 ^ N.factorial - 1, ?_, ?_⟩
  · have hp : 1 < (2 : ℕ) ^ N.factorial :=
      one_lt_pow₀ (by decide) (Nat.factorial_pos N).ne'
    omega
  intro m hm hN
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < m) hN
  have hne : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact (Nat.factorial_pos N).ne' hk
  refine ⟨2 ^ k, one_lt_pow₀ (by decide) hne, ?_⟩
  rw [shift_power, hk, Nat.mul_comm m, pow_mul]

theorem repeated_form_excess (n k : ℕ) (hn : 2 < n) (hk : 0 < k) :
    2 * (n+1) * ((n-1)*k) < 2*n*((n-1)*k) + n*(n-1)*k := by
  have h : 0 < (n-1)*k := Nat.mul_pos (by omega) hk
  have h' := Nat.mul_lt_mul_of_pos_right hn h
  nlinarith

end EffectiveSUnitAndSubspace.ArithmeticCounterexamples

#print axioms EffectiveSUnitAndSubspace.ArithmeticCounterexamples.pell_succ
#print axioms EffectiveSUnitAndSubspace.ArithmeticCounterexamples.pell_norm
#print axioms EffectiveSUnitAndSubspace.ArithmeticCounterexamples.pell_growth
#print axioms EffectiveSUnitAndSubspace.ArithmeticCounterexamples.pell_distinct
#print axioms EffectiveSUnitAndSubspace.ArithmeticCounterexamples.dependent_pair
#print axioms EffectiveSUnitAndSubspace.ArithmeticCounterexamples.polynomial_origin
#print axioms EffectiveSUnitAndSubspace.ArithmeticCounterexamples.shift_power
#print axioms EffectiveSUnitAndSubspace.ArithmeticCounterexamples.many_exponents
#print axioms EffectiveSUnitAndSubspace.ArithmeticCounterexamples.repeated_form_excess
