module

public import SingmasterPascalAndErdosMoserSystems.SpmEmBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem shift_first {R : Type*} [CommRing R] {x : R} (y : R) (hx : x ^ 2 = 0) (r : ℕ) :
    (x + y) ^ (r + 1) = y ^ (r + 1) + x * (r + 1 : R) * y ^ r := by
  induction r with
  | zero => simp [add_comm]
  | succ r ih =>
    rw [pow_succ _ (r + 1), ih, Nat.cast_succ]
    linear_combination ((r + 1 : R) * y ^ r) * hx

theorem even_times_triangle {k : ℕ} (he : Even k) (p : ℕ) :
    p ∣ k * ∑ j ∈ Finset.range p, j := by
  obtain ⟨r, rfl⟩ := he
  refine ⟨r * (p - 1), ?_⟩
  rw [← mul_two, mul_assoc, mul_comm 2, Finset.sum_range_id_mul_two]
  ring

theorem lift_row {n p k : ℕ} (hd : p ∣ n) (hk : 0 < k) (he : Even k) (i : ℕ) :
    (∑ j ∈ Finset.range p, ((n : ZMod (n * p)) * j + i) ^ k) =
      p * (i : ZMod (n * p)) ^ k := by
  have h0 : (n : ZMod (n * p)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, sq]
    exact Nat.mul_dvd_mul_left _ hd
  have h1 : (n : ZMod (n * p)) * ((∑ j ∈ Finset.range p, (j : ZMod (n * p))) * k) = 0 := by
    rw [← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, mul_comm _ k]
    exact Nat.mul_dvd_mul_left _ (even_times_triangle he p)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have shift (j : ℕ) := shift_first (i : ZMod (n * p))
    (show ((n : ZMod (n * p)) * j) ^ 2 = 0 by rw [mul_pow, h0, zero_mul]) r
  simp_rw [shift]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc (n : ZMod (n * p)),
    ← Nat.cast_succ, h1, zero_mul, add_zero]

theorem lift_period {n p k : ℕ} (hd : p ∣ n) (hk : 0 < k) (he : Even k) :
    (powers (n * p) k : ZMod (n * p)) = p * (powers n k : ZMod (n * p)) := by
  rw [block_sum, Finset.sum_comm, powers_cast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => lift_row hd hk he i

end Spm.Em
