import ListEdgeColoringPfaffianAndBurnsideSystems.LecWalls

import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Family

variable {n p k a : ℕ}

def level (p k : ℕ) := ∑ i ∈ Finset.range k, (p ^ i - 1)

def halfLevel (p k : ℕ) := ∑ i ∈ Finset.range k, (p ^ i - 1) / 2

def half (p k : ℕ) := (p ^ k - 1) / 2

theorem level_step (p k : ℕ) : level p (k + 1) = level p k + (p ^ k - 1) := by
  rw [level, Finset.sum_range_succ]
  rfl

theorem half_step (p k : ℕ) : halfLevel p (k + 1) = halfLevel p k + half p k := by
  rw [halfLevel, Finset.sum_range_succ]
  rfl

theorem dyadic_level (k : ℕ) : level 2 k = 2 ^ k - (k + 1) := by
  induction k with
  | zero => simp [level]
  | succ k ih =>
    rw [level_step, ih, pow_succ]
    have := Nat.lt_two_pow_self (n := k)
    omega

theorem signed_factorial (h : 2 * a ≤ n) :
    (a.factorial : ℤ) ∣ Rounds.signed (Fin n) :=
  Rounds.small_factorial (by rwa [Fintype.card_fin])

theorem signed_power (p : ℕ) (h : 2 * a ≤ n) :
    (p : ℤ) ^ multiplicity p a.factorial ∣ Rounds.signed (Fin n) := by
  apply dvd_trans _ (signed_factorial h)
  rw [← Int.natCast_pow]
  exact Nat.cast_dvd_cast (pow_multiplicity_dvd p a.factorial)

theorem half_double (ho : Odd p) (k : ℕ) : p ^ k = half p k * 2 + 1 := by
  obtain ⟨t, ht⟩ := (ho.pow : Odd (p ^ k))
  unfold half
  omega

theorem half_rec (ho : Odd p) (k : ℕ) :
    half p (k + 1) = p * half p k + (p - 1) / 2 := by
  have hs := half_double ho (k + 1)
  rw [pow_succ', half_double ho k, mul_add, ← mul_assoc, mul_one] at hs
  omega

variable [Fact p.Prime]

theorem pred_factorial (p : ℕ) [Fact p.Prime] (k : ℕ) :
    multiplicity p (p ^ k - 1).factorial = level p k := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    simp only [pow_zero, Nat.sub_self, Nat.factorial_zero, level, Finset.range_zero,
      Finset.sum_empty]
    exact multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
  | succ k ih =>
    have he : p ^ (k + 1) - 1 = p * (p ^ k - 1) + (p - 1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      have hb := Nat.mul_le_mul_left p (Nat.pow_pos (n := k) hp.pos)
      have hp' := hp.pos
      omega
    rw [he, multiplicity_factorial_mul_add _ (Nat.sub_lt hp.pos (by decide)),
      multiplicity_factorial_mul, ih, level_step]

theorem half_factorial (ho : Odd p) (k : ℕ) :
    multiplicity p (half p k).factorial = halfLevel p k := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    simp only [half, pow_zero, Nat.sub_self, Nat.zero_div, Nat.factorial_zero, halfLevel,
      Finset.range_zero, Finset.sum_empty]
    exact multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
  | succ k ih =>
    have lt : (p - 1) / 2 < p := by have := hp.pos; omega
    rw [half_rec ho, multiplicity_factorial_mul_add _ lt, multiplicity_factorial_mul,
      ih, half_step]

theorem half_pred_factorial (ho : Odd p) (k : ℕ) :
    multiplicity p (half p k - 1).factorial = halfLevel p k := by
  have hp : p.Prime := Fact.out
  have hb : 3 ≤ p := by have := hp.two_le; rw [Nat.odd_iff] at ho; omega
  cases k with
  | zero =>
    rw [← half_factorial ho]
    simp [half]
  | succ k =>
    have he : half p (k + 1) - 1 = p * half p k + ((p - 1) / 2 - 1) := by
      rw [half_rec ho]
      omega
    have lt : (p - 1) / 2 - 1 < p := by omega
    rw [he, multiplicity_factorial_mul_add _ lt, multiplicity_factorial_mul, half_factorial ho,
      half_step]

end Lec.Family
