module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmPillaiHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem small_product {a b H : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a^2 ≤ H) (hb' : b^3 ≤ H) : (a*b)^6 ≤ H^5 := by
  have h : 0 ≤ H := (sq_nonneg _).trans ha'
  rw [mul_pow,show a^6 = (a^2)^3 by ring,show b^6 = (b^3)^2 by ring,
    show H^5 = H^3*H^2 by ring]
  gcongr

theorem pillai_absorb {Z H K c : ℝ} (hh : 0 < H) (_hk : 0 ≤ K) (hc : 0 ≤ c)
    (hz : 0 ≤ Z) (hl : Z^6 ≤ H^5) (h : H ≤ K*(c*Z)^(1+1/6:ℝ)) :
    H ≤ K^36*c^42 := by
  have hp := pow_le_pow_left₀ hh.le h 36
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ c*Z),
    show (1+1/6:ℝ)*↑(36:ℕ) = (↑(42:ℕ):ℝ) by norm_num, Real.rpow_natCast, mul_pow,
    show Z^42 = (Z^6)^7 by ring, ← mul_assoc] at hp
  apply (mul_le_mul_iff_left₀ (pow_pos hh 35)).mp
  rw [show H*H^35 = H^36 by ring]
  exact hp.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) hl 7).trans_eq (by ring)) (by positivity))

theorem square_difference {a b c : ℕ} (hc : 0 < c) (h : Nat.dist (a^2) (b^2) = c) :
    max (a^2) (b^2) ≤ c^2 := by
  rcases le_total a b with hl|hl
  · have he := Nat.pow_le_pow_left hl 2
    rw [Nat.dist_eq_sub_of_le he] at h
    rw [max_eq_right he]
    apply Nat.pow_le_pow_left
    have ht : a < b := lt_of_le_of_ne hl (by rintro rfl; omega)
    nlinarith [Nat.mul_le_mul_right (a+b) (show a+1 ≤ b from ht), Nat.sub_add_cancel he]
  · have he := Nat.pow_le_pow_left hl 2
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le he] at h
    rw [max_eq_left he]
    apply Nat.pow_le_pow_left
    have ht : b < a := lt_of_le_of_ne hl (by rintro rfl; omega)
    nlinarith [Nat.mul_le_mul_right (a+b) (show b+1 ≤ a from ht), Nat.sub_add_cancel he]

end Iwm
