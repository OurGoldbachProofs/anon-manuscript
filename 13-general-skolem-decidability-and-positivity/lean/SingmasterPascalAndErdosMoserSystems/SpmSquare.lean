module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem triangle_square {n t : ℕ} (hn : 1 ≤ n) (h : n.choose 2 = t) :
    8*t+1 = (2*n-1)^2 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have a := Nat.descFactorial_eq_factorial_mul_choose (s+1) 2
  norm_num [Nat.descFactorial, Nat.factorial, h] at a
  rw [show 2*(s+1)-1 = 2*s+1 by omega]
  nlinarith

theorem radical_product_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    UniqueFactorizationMonoid.radical (x*y) ≤
    UniqueFactorizationMonoid.radical x * UniqueFactorizationMonoid.radical y := by
  have nonzero {a : ℕ} (ha : 0 < a) :
      0 < UniqueFactorizationMonoid.radical a :=
    Nat.pos_of_ne_zero fun e => by
      have d : UniqueFactorizationMonoid.radical a ∣ a :=
        UniqueFactorizationMonoid.radical_dvd_self
      rw [e, zero_dvd_iff] at d
      omega
  exact Nat.le_of_dvd (Nat.mul_pos (nonzero hx) (nonzero hy))
    UniqueFactorizationMonoid.radical_mul_dvd

theorem ramified_rad {x y d : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) :
    UniqueFactorizationMonoid.radical (x * y^d) ≤ x*y := by
  have h := radical_product_le hx (pow_pos hy d)
  rw [UniqueFactorizationMonoid.radical_pow y hd.ne'] at h
  exact h.trans (Nat.mul_le_mul (Nat.le_of_dvd hx UniqueFactorizationMonoid.radical_dvd_self)
    (Nat.le_of_dvd hy UniqueFactorizationMonoid.radical_dvd_self))

end Spm
