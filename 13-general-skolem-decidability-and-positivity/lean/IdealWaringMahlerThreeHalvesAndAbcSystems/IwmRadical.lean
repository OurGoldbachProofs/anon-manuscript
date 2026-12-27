module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmPrimitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem rad_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) : rad m ≤ rad n :=
  Nat.le_of_dvd (Nat.radical_pos _) (UniqueFactorizationMonoid.radical_dvd_radical h hn.ne')

theorem rad_mul (a b : ℕ) : rad (a*b) ≤ rad a * rad b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
    UniqueFactorizationMonoid.radical_mul_dvd

theorem rad_pow (a k : ℕ) : rad (a ^ k) ≤ rad a :=
  Nat.le_of_dvd (Nat.radical_pos _) UniqueFactorizationMonoid.radical_pow_dvd

theorem radical_quotient {u v k a b c t : ℕ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < a) (ht : 0 < t) (hb : b ∣ u ^ k) (hc : c = t * v ^ k) :
    rad (a*b*c) ≤ rad (u*v) * (a*t) := by
  have h : a*b*c ∣ (u*v)^k * (a*t) := by
    rw [mul_pow, hc, show a*b*(t*v^k) = b * v^k * (a*t) by ring]
    exact mul_dvd_mul (mul_dvd_mul hb (dvd_refl _)) (dvd_refl _)
  refine (rad_mono h (by positivity)).trans ((rad_mul _ _).trans ?_)
  exact Nat.mul_le_mul (rad_pow _ _) (Nat.radical_le_self_iff.mpr (by positivity))

theorem rad_six : rad (3*2) = 6 := by
  have h : IsRelPrime (3:ℕ) 2 := by
    intro n hn hn'
    have hg := Nat.dvd_gcd hn hn'
    exact isUnit_of_dvd_one (by simpa using hg)
  unfold rad
  rw [UniqueFactorizationMonoid.radical_mul h,
    UniqueFactorizationMonoid.radical_of_prime (Nat.prime_iff.mp (by decide)),
    UniqueFactorizationMonoid.radical_of_prime (Nat.prime_iff.mp (by decide))]
  rfl

end Iwm
