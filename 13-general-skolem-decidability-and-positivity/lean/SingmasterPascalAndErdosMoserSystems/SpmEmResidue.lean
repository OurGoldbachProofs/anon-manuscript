module

public import SingmasterPascalAndErdosMoserSystems.SpmEmDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem odd_four {m k : ℕ} (hm : Odd m) (hk : Even k) : (m : ZMod 4) ^ k = 1 := by
  have hx : (m : ZMod 4) ^ 2 = 1 := by
    obtain ⟨a, rfl⟩ := hm
    push_cast
    have hz : (4 : ZMod 4) = 0 := by decide
    linear_combination ((a : ZMod 4) ^ 2 + a) * hz
  obtain ⟨r, hr⟩ := even_iff_two_dvd.mp hk
  rw [hr, pow_mul, hx, one_pow]

theorem even_four {m k : ℕ} (hm : Even m) (hk : Even k) (hp : 0 < k) :
    (m : ZMod 4) ^ k = 0 := by
  obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp hm
  obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp hk
  rw [pow_mul, Nat.cast_mul, mul_pow]
  have hz : ((2 : ℕ) : ZMod 4) ^ 2 = 0 := by decide
  rw [hz, zero_mul, zero_pow (show r ≠ 0 by omega)]

theorem pairs_four {k : ℕ} (hk : Even k) (hp : 0 < k) (r : ℕ) :
    (powers (2 * r) k : ZMod 4) = r := by
  induction r with
  | zero => simp [powers]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, powers_succ, powers_succ,
      Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, ih,
      even_four (even_two_mul r) hk hp, odd_four (by exact ⟨r, rfl⟩) hk,
      add_zero, Nat.cast_succ]

theorem Solution.plus_sum {m k : ℕ} (h : Solution m k) : powers (m + 1) k = 2 * m ^ k := by
  rw [powers_succ, h.2.2, two_mul]

theorem Solution.mod_eight {m k : ℕ} (h : Solution m k) : m % 8 = 3 := by
  rcases le_or_gt m 3 with hm | hm
  · rw [((small_iff hm).mp h).1]
  have he := h.even hm
  have ho := Nat.odd_iff.mp h.odd_base
  have hx := pairs_four he h.2.1 ((m + 1) / 2)
  rw [show 2 * ((m + 1) / 2) = m + 1 by omega, h.plus_sum, Nat.cast_mul, Nat.cast_pow,
    odd_four h.odd_base he, mul_one, ZMod.natCast_eq_natCast_iff] at hx
  unfold Nat.ModEq at hx
  omega

theorem Solution.eleven {m k : ℕ} (h : Solution m k) (hm : 3 < m) : 11 ≤ m := by
  have := h.mod_eight
  omega

end Spm.Em
