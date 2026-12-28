module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

/-- The term at zero vanishes for every exponent used in the equation. -/
def powers (m k : ℕ) : ℕ := ∑ i ∈ Finset.range m, i ^ k

def Solution (m k : ℕ) : Prop := 0 < m ∧ 0 < k ∧ powers m k = m ^ k

def Scaled (a m k : ℕ) : Prop := 0 < m ∧ 0 < k ∧ powers m k = a * m ^ k

theorem Solution.scaled {m k : ℕ} (h : Solution m k) : Scaled 1 m k :=
  ⟨h.1, h.2.1, by rw [one_mul, h.2.2]⟩

theorem powers_succ (m k : ℕ) : powers (m + 1) k = powers m k + m ^ k :=
  Finset.sum_range_succ _ _

theorem powers_cast {R : Type*} [Semiring R] (m k : ℕ) :
    (powers m k : R) = ∑ i ∈ Finset.range m, (i : R) ^ k := by
  simp [powers]

theorem three_one : Solution 3 1 := by
  norm_num [Solution, powers, Finset.sum_range_succ]

theorem linear_iff (m : ℕ) : Solution m 1 ↔ m = 3 := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ three_one⟩
  have t := Finset.sum_range_id_mul_two m
  have he : (∑ i ∈ Finset.range m, i) = m := by simpa [powers] using h.2.2
  rw [he] at t
  have := Nat.eq_of_mul_eq_mul_left h.1 t
  omega

theorem small_iff {m k : ℕ} (hm : m ≤ 3) : Solution m k ↔ m = 3 ∧ k = 1 := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; exact three_one⟩
  obtain ⟨hm', hk, eq⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  interval_cases m
  · simp [powers] at eq
  · simp [powers, Finset.sum_range_succ] at eq
    have := Nat.one_lt_pow (Nat.succ_ne_zero j) (by decide : 1 < 2)
    omega
  · simp only [powers, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_pow (Nat.succ_ne_zero j), one_pow, zero_add] at eq
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      have hlt : 2 ^ (j + 1) ≤ (3 : ℕ) ^ (j + 1) := Nat.pow_le_pow_left (by decide) _
      have hon := Nat.one_lt_pow (Nat.succ_ne_zero j) (by decide : 1 < 2)
      rw [pow_succ, pow_succ 3] at eq
      omega

end Spm.Em
