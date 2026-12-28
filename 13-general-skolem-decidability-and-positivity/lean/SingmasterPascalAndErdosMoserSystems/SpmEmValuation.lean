module

public import SingmasterPascalAndErdosMoserSystems.SpmEmEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

/-- The extra power of the prime survives even if it divides the exponent. -/
def modulus (m p k : ℕ) : ℕ := m * p ^ (k.factorization p + 1)

theorem index_bound {p : ℕ} (hp : 3 ≤ p) (r : ℕ) : r + 2 < p ^ (r + 1) := by
  induction r with
  | zero => simp only [zero_add, pow_one]; exact hp
  | succ r ih =>
    rw [pow_succ]
    nlinarith

theorem index_valuation {p : ℕ} (hp : p.Prime) (ho : 3 ≤ p) (r : ℕ) :
    (r + 2).factorization p ≤ r := by
  by_contra! h
  have hd := (hp.pow_dvd_iff_le_factorization (show r + 2 ≠ 0 by omega)).mpr h
  exact (index_bound ho r).not_ge (Nat.le_of_dvd (by omega) hd)

theorem coefficient_dvd {m p k : ℕ} (hp : p.Prime) (ho : 3 ≤ p) (hd : p ∣ m)
    (hk : 0 < k) (r : ℕ) : modulus m p k ∣ m ^ (r + 2) * k.choose (r + 2) := by
  by_cases hz : k.choose (r + 2) = 0
  · rw [hz, mul_zero]
    exact dvd_zero _
  have hk' : k ∣ k.choose (r + 2) * (r + 2) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.choose_succ_right_eq, ← Nat.choose_mul_succ_eq]
    exact dvd_mul_left _ _
  have hv : p ^ (k.factorization p) ∣ k.choose (r + 2) * (r + 2) :=
    ((hp.pow_dvd_iff_le_factorization hk.ne').mpr le_rfl).trans hk'
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hz (by omega)),
    Nat.factorization_mul hz (by omega), Finsupp.add_apply] at hv
  have ht : p ^ (k.factorization p + 1) ∣ p ^ (r + 1) * k.choose (r + 2) := by
    have hn : p ^ (r + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hn hz),
      Nat.factorization_mul hn hz, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul, hp.factorization_self, mul_one]
    have := index_valuation hp ho r
    omega
  rw [modulus, pow_succ' m, mul_assoc]
  exact Nat.mul_dvd_mul_left _ (ht.trans (Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd hd _) _))

theorem base_vanish {m p k : ℕ} (hp : p.Prime) (ho : 3 ≤ p) (hd : p ∣ m)
    (hk : 2 ≤ k) : modulus m p k ∣ m ^ k := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hr
  subst k
  simpa using coefficient_dvd hp ho hd (show 0 < r + 2 by omega) r

theorem shift_mod {m p k : ℕ} (hp : p.Prime) (ho : 3 ≤ p) (hd : p ∣ m)
    (hk : 0 < k) (x : ℕ) :
    (((m + x) ^ k : ℕ) : ZMod (modulus m p k)) =
      (x : ZMod (modulus m p k)) ^ k + (m : ZMod (modulus m p k)) * k * x ^ (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.cast_pow, Nat.cast_add, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  have ht (j : ℕ) : (m : ZMod (modulus m p (r + 1))) ^ (j + 2) *
      (x : ZMod (modulus m p (r + 1))) ^ (r + 1 - (j + 2)) *
      ((r + 1).choose (j + 2) : ZMod (modulus m p (r + 1))) = 0 := by
    rw [mul_right_comm, ← Nat.cast_pow, ← Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr
      (coefficient_dvd hp ho hd (by omega) j), zero_mul]
  simp_rw [ht]
  simp [mul_comm, mul_left_comm, mul_assoc, add_comm]

end Spm.Em
