module

public import SingmasterPascalAndErdosMoserSystems.SpmEmValuation
public import SingmasterPascalAndErdosMoserSystems.SpmEmMultiplier

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem cancel_exponent {m p k n : ℕ} (hp : p.Prime) (hm : 0 < m) (hk : 0 < k)
    (hd : modulus m p k ∣ m * k * n) : p ∣ n := by
  rw [modulus, mul_assoc, Nat.mul_dvd_mul_iff_left hm] at hd
  by_cases hn : n = 0
  · rw [hn]; exact dvd_zero _
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hk.ne' hn), Nat.factorization_mul hk.ne' hn,
    Finsupp.add_apply] at hd
  rw [← pow_one p, hp.pow_dvd_iff_le_factorization hn]
  omega

theorem translated_block {m p k : ℕ} (hp : p.Prime) (ho : 3 ≤ p) (hd : p ∣ m)
    (hk : 0 < k) (t : ℕ) :
    ((∑ i ∈ Finset.range t, (m + (2 * i + 1)) ^ k : ℕ) : ZMod (modulus m p k)) =
    ((oddSum t k + m * k * oddSum t (k - 1) : ℕ) : ZMod (modulus m p k)) := by
  rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, oddSum, oddSum,
    Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shift_mod hp ho hd hk, Nat.cast_pow, Nat.cast_pow]

theorem Scaled.odd_zero {m a k p t : ℕ} (h : Scaled a m k) (hk : 2 ≤ k)
    (hp : p.Prime) (ho : 3 ≤ p) (hd : p ∣ m) (hm : m = 2 * t + 1) :
    p ∣ oddSum t (k - 1) := by
  have hn := h.1
  have hs : (powers m k : ZMod (modulus m p k)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, h.2.2]
    exact dvd_mul_of_dvd_right (base_vanish hp ho hd hk) _
  have he := double_split t k
  rw [← hm] at he
  have he' := congrArg (Nat.cast : ℕ → ZMod (modulus m p k)) he
  rw [Nat.cast_mul, hs, mul_zero, Nat.cast_add, translated_block hp ho hd h.2.1,
    Nat.cast_add, ← add_assoc, ← Nat.cast_add, ← even_odd, ← hm, hs, zero_add,
    eq_comm, ZMod.natCast_eq_zero_iff] at he'
  exact cancel_exponent hp hn h.2.1 he'

end Spm.Em
