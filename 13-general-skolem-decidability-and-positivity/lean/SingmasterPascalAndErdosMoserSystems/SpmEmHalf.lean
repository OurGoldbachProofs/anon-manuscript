module

public import SingmasterPascalAndErdosMoserSystems.SpmEmOddTest
public import SingmasterPascalAndErdosMoserSystems.SpmEmTail
public import SingmasterPascalAndErdosMoserSystems.SpmEmDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem odd_exponent {p k : ℕ} (hp : p.Prime) (ho : 3 ≤ p) (he : Even k) (hk : 0 < k) :
    Odd (k - 1) ∧ ¬p - 1 ∣ k - 1 := by
  have h1 : Odd (k - 1) := by
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at he
    omega
  refine ⟨h1, fun hd => ?_⟩
  have hx := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp (hp.even_sub_one (by omega))).trans hd)
  rw [Nat.even_iff] at hx
  rw [Nat.odd_iff] at h1
  omega

theorem Scaled.half_vanish {a m k p : ℕ} (h : Scaled a m k) (he : Even k)
    (hp : p.Prime) (ho : 3 ≤ p) (hd : p ∣ m) :
    p ∣ powers ((p + 1) / 2) (k - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hm := h.odd_base he
  have hk := h.2.1
  have hk2 : 2 ≤ k := by rw [Nat.even_iff] at he; omega
  obtain ⟨t, ht⟩ := hm
  have ht' : t + 1 = (m + 1) / 2 := by omega
  have hv := h.odd_zero hk2 hp ho hd ht
  have hn := (odd_exponent hp ho he hk).2
  have hk' : 0 < k - 1 := by omega
  have hz := prime_blocks hp hd hk'
  rw [ite_eq_right hn, mul_zero] at hz
  have hs : powers m (k - 1) = 2 ^ (k - 1) * powers (t + 1) (k - 1) + oddSum t (k - 1) :=
    ht.symm ▸ even_odd t (k - 1)
  rw [hs, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ p).mpr hv, add_zero, Nat.cast_mul,
    Nat.cast_pow, ht', residue_sum hp hk' hn, half_residue hp.one_lt hd (h.odd_base he)] at hz
  have hn2 : ((2 : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  exact (ZMod.natCast_eq_zero_iff _ _).mp
    ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn2))

theorem powers_period {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hn : ¬p - 1 ∣ k) (m : ℕ) :
    (powers m k : ZMod p) = (powers m (k % (p - 1)) : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [powers_cast, powers_cast]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ZMod p) = 0
  · rw [hi, zero_pow hk.ne', zero_pow (mt Nat.dvd_of_mod_eq_zero hn)]
  conv_lhs => rw [← Nat.mod_add_div k (p - 1), pow_add, pow_mul,
    ZMod.pow_card_sub_one_eq_one hi, one_pow, mul_one]

theorem Scaled.half_test {a m k p : ℕ} (h : Scaled a m k) (he : Even k)
    (hp : p.Prime) (ho : 3 ≤ p) (hd : p ∣ m) :
    ∃ r : ℕ, r < p - 1 ∧ r % 2 = 1 ∧ p ∣ powers ((p + 1) / 2) r := by
  have hk := h.2.1
  obtain ⟨hodd, hn⟩ := odd_exponent hp ho he hk
  have ht := h.half_vanish he hp ho hd
  have hk' : 0 < k - 1 := by rw [Nat.even_iff] at he; omega
  rw [← ZMod.natCast_eq_zero_iff, powers_period hp hk' hn, ZMod.natCast_eq_zero_iff] at ht
  refine ⟨(k - 1) % (p - 1), Nat.mod_lt _ (by omega), ?_, ht⟩
  rw [Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp (hp.even_sub_one (by omega)))]
  exact Nat.odd_iff.mp hodd

end Spm.Em
