module

public import SingmasterPascalAndErdosMoserSystems.SpmEmHalf

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

noncomputable def direct (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => direct k n + n ^ k

theorem direct_eq (m k : ℕ) : direct k m = powers m k := by
  induction m with
  | zero => simp [powers, direct]
  | succ m ih => rw [powers_succ, direct, ih]

noncomputable def residues (p r : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => direct r (n + 1) % p == (n + 1) ^ r % p || residues p r n

noncomputable def possible (p r : ℕ) : Bool :=
  direct (r - 1) ((p + 1) / 2) % p == 0 || residues p r (p - 1)

theorem residues_of_hit {p r i : ℕ} (hi : 0 < i) (hh : powers i r % p = i ^ r % p)
    (n : ℕ) (hn : i ≤ n) : residues p r n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [residues, Bool.or_eq_true]
    rcases eq_or_lt_of_le hn with he | ht
    · left
      rw [← he, direct_eq, hh, beq_self_eq_true]
    right
    exact ih (by omega)

theorem Solution.remainder {m k p : ℕ} (h : Solution m k) (hp : p.Prime)
    (hn : ¬p - 1 ∣ k) (hd : ¬p ∣ m) :
    powers (m % p) (k % (p - 1)) % p = (m % p) ^ (k % (p - 1)) % p := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  have h0 := mt (ZMod.natCast_eq_zero_iff m p).mp hd
  rw [← powers_period hp h.2.1 hn, ← residue_sum hp h.2.1 hn, h.2.2,
    Nat.cast_pow, Nat.cast_pow, ZMod.natCast_mod]
  conv_lhs => rw [← Nat.mod_add_div k (p - 1), pow_add, pow_mul,
    ZMod.pow_card_sub_one_eq_one h0, one_pow, mul_one]

theorem Solution.admissible {m k p : ℕ} (h : Solution m k) (hm : 3 < m) (hp : p.Prime)
    (ho : 3 ≤ p) (hn : ¬p - 1 ∣ k) : possible p (k % (p - 1)) = true := by
  rw [possible, Bool.or_eq_true]
  by_cases hd : p ∣ m
  · left
    have he := h.even hm
    have ho' := (odd_exponent hp ho he h.2.1).2
    have hk := h.2.1
    have hk' : 0 < k - 1 := by rw [Nat.even_iff] at he; omega
    have hv := h.scaled.half_vanish he hp ho hd
    have hr : (k - 1) % (p - 1) = k % (p - 1) - 1 := by
      have hn' : k % (p - 1) ≠ 0 := mt Nat.dvd_of_mod_eq_zero hn
      have hl := Nat.mod_lt k (show 0 < p - 1 by omega)
      conv_lhs => rw [← Nat.mod_add_div k (p - 1), show k % (p - 1) + (p - 1) * (k / (p - 1)) - 1 = k % (p - 1) - 1 + (p - 1) * (k / (p - 1)) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [← ZMod.natCast_eq_zero_iff, powers_period hp hk' ho', hr,
      ZMod.natCast_eq_zero_iff] at hv
    rw [direct_eq, Nat.mod_eq_zero_of_dvd hv, beq_self_eq_true]
  right
  exact residues_of_hit (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd))
    (h.remainder hp hn hd) _ (Nat.le_sub_one_of_lt (Nat.mod_lt m hp.pos))

theorem Solution.exclude {m k p r : ℕ} (h : Solution m k) (hm : 3 < m) (hp : p.Prime)
    (ho : 3 ≤ p) (hr : 0 < r) (hf : possible p r = false) : k % (p - 1) ≠ r := by
  intro he
  have hn : ¬p - 1 ∣ k := fun hd => hr.ne (he.symm.trans (Nat.mod_eq_zero_of_dvd hd)).symm
  have ht := h.admissible hm hp ho hn
  rw [he, hf] at ht
  contradiction

end Spm.Em
