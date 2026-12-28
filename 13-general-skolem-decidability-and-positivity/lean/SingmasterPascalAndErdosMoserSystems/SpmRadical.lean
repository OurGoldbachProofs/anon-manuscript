module

public import SingmasterPascalAndErdosMoserSystems.SpmSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem power_rad {u v d : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) :
    UniqueFactorizationMonoid.radical (1*(8*u^d)*v^2) ≤ 2*u*v := by
  rw [one_mul]
  have a := radical_product_le (show 0 < 8*u^d by positivity) (pow_pos hv 2)
  rw [UniqueFactorizationMonoid.radical_pow v (by decide : 2 ≠ 0)] at a
  have b := radical_product_le (by decide : 0 < 2^3) (pow_pos hu d)
  rw [UniqueFactorizationMonoid.radical_pow u hd.ne',
    UniqueFactorizationMonoid.radical_pow 2 (by decide : 3 ≠ 0)] at b
  exact a.trans (Nat.mul_le_mul (b.trans (Nat.mul_le_mul
    (Nat.le_of_dvd (by decide) UniqueFactorizationMonoid.radical_dvd_self)
    (Nat.le_of_dvd hu UniqueFactorizationMonoid.radical_dvd_self)))
    (Nat.le_of_dvd hv UniqueFactorizationMonoid.radical_dvd_self))

theorem high_power_gap {u v d : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : 3 ≤ d)
    (he : 1+8*u^d = v^2) : (2*u*v)^7 < (v^2)^6 := by
  have a : (2*u)^7 < v^5 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 5 2, pow_mul v, ← he]
    have b := Nat.pow_le_pow_right hu hd
    calc
      _ < (8*u^3)^5 := by
        have h := Nat.pow_le_pow_right hu (by decide : 14 ≤ 15)
        rw [mul_pow, mul_pow, ← pow_mul]
        exact Nat.mul_lt_mul_of_lt_of_le (by decide) h (by positivity)
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow, ← pow_mul, show 2*6 = 5+7 by decide, pow_add]
  exact Nat.mul_lt_mul_of_pos_right a (by positivity)

theorem square_transfer {n m l : ℕ} (hn : 1 ≤ n) (h : n.choose 2 = m.choose l) :
    8*m.descFactorial l + l.factorial = l.factorial * (2*n-1)^2 := by
  rw [← triangle_square hn h, Nat.descFactorial_eq_factorial_mul_choose]
  ring

theorem binary_comparison {n m l : ℕ} (hn : 1 ≤ n) (h : n.choose 2 = m.choose l)
    (hm : l ≤ m) :
    UniqueFactorizationMonoid.radical (8*m.descFactorial l+l.factorial)^4 ≤
      l.factorial^4 * 81 * m^(2*l) := by
  rw [square_transfer hn h]
  have a := ramified_rad (Nat.factorial_pos l) (show 0 < 2*n-1 by omega)
    (by decide : 0 < 2)
  have b : (2*n-1)^2 ≤ 9*m^l := by
    rw [← triangle_square hn h]
    have : 0 < m.choose l := Nat.choose_pos hm
    have u := Nat.choose_le_pow m l
    omega
  apply (Nat.pow_le_pow_left a 4).trans
  rw [mul_pow, show 4 = 2 * 2 by decide, pow_mul (2*n-1)]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 2)).trans
  rw [mul_pow, ← pow_mul, Nat.mul_comm l 2]
  exact le_of_eq (by ring)

end Spm
