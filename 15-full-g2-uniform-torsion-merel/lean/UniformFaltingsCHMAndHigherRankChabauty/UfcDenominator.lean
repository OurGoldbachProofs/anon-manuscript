import UniformFaltingsCHMAndHigherRankChabauty.UfcSquareClass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

theorem primitiveQuartic {e u v w : ℤ} (hc : IsCoprime u v)
    (hw : w ^ 2 = u ^ 4 + 3 * e * u ^ 2 * v ^ 2 + 3 * v ^ 4) :
    IsCoprime u 3 := by
  apply IsCoprime.symm
  apply Int.prime_three.coprime_iff_not_dvd.mpr
  rintro ⟨k, hk⟩
  rw [hk] at hw hc
  have h3 : (3 : ℤ) ∣ w ^ 2 := ⟨27*k^4 + 9*e*k^2*v^2 + v^4, by rw [hw]; ring⟩
  obtain ⟨t,ht⟩ := Int.prime_three.dvd_of_dvd_pow h3
  rw [ht] at hw
  have hd : (3 : ℤ) ∣ v ^ 4 := by
    refine ⟨t^2 - 9*k^4 - 3*e*k^2*v^2, ?_⟩
    linarith
  exact Int.prime_three.coprime_iff_not_dvd.mp hc.of_mul_left_left
    (Int.prime_three.dvd_of_dvd_pow hd)

theorem noCancellation {e u v w : ℤ} (he : e ^ 2 = 1) (hc : IsCoprime u v)
    (hw : w ^ 2 = u ^ 4 + 3 * e * u ^ 2 * v ^ 2 + 3 * v ^ 4) :
    IsCoprime (u*v*w) (u ^ 4 - 3 * v ^ 4) := by
  have h3 := primitiveQuartic hc hw
  have hu : IsCoprime u (u ^ 4 - 3 * v ^ 4) := by
    rw [show u ^ 4 - 3 * v ^ 4 = -(3 * v ^ 4) + u * u^3 by ring]
    exact (h3.mul_right hc.pow_right).neg_right.add_mul_left_right _
  have hv : IsCoprime v (u ^ 4 - 3 * v ^ 4) := by
    rw [show u ^ 4 - 3 * v ^ 4 = u^4 + v * (-3*v^3) by ring]
    exact hc.symm.pow_right.add_mul_left_right _
  have cw : IsCoprime w v := by
    have ht : IsCoprime v (w ^ 2) := by
      rw [hw, show u ^ 4 + 3 * e * u ^ 2 * v ^ 2 + 3 * v ^ 4 =
        u ^ 4 + v * (3 * e * u ^ 2 * v + 3 * v ^ 3) by ring]
      exact hc.symm.pow_right.add_mul_left_right _
    rw [sq] at ht
    exact ht.symm.of_mul_left_left
  have c3 : IsCoprime w 3 := by
    have ht : IsCoprime (3 : ℤ) (w ^ 2) := by
      rw [hw, show u ^ 4 + 3 * e * u ^ 2 * v ^ 2 + 3 * v ^ 4 =
        u ^ 4 + 3 * (e * u ^ 2 * v ^ 2 + v ^ 4) by ring]
      exact h3.symm.pow_right.add_mul_left_right _
    rw [sq] at ht
    exact ht.symm.of_mul_left_left
  let m := u ^ 2 + 2 * e * v ^ 2
  have cm : IsCoprime w m := by
    have hh : v^4 = w^2 + m * (-(u^2 + e * v^2)) := by
      unfold m
      linear_combination -hw + 2 * v^4 * he
    have h := (show IsCoprime w (v^4) from cw.pow_right)
    rw [hh, add_comm, sq w, IsCoprime.add_mul_left_right_iff] at h
    exact h.symm.of_mul_left_left.symm
  have hd : u ^ 4 - 3*v^4 = -(3*e*v^2*m) + w*w := by
    unfold m
    linear_combination -hw + 6 * v^4 * he
  refine (hu.mul_left hv).mul_left ?_
  rw [hd, IsCoprime.add_mul_left_right_iff]
  have ce : IsCoprime w e := (copUnit (show IsUnit e from
    isUnit_iff_exists_inv'.mpr ⟨e, by simpa only [sq] using he⟩)).symm
  exact (((c3.mul_right ce).mul_right cw.pow_right).mul_right cm).neg_right

theorem denominatorStep {e : ℤ} {s u r : ℚ} (he : e ^ 2 = 1)
    (hr : (u*r)^2 = u^4 + 3*(e : ℚ)*u^2 + 3)
    (hs : u^4 - 3 = 2*s*u^2*r) :
    u.den < s.den ∨ (u^2 = 1 ∧ (e : ℚ) = -1) := by
  have hv : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hv' : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
  rw [← u.num_div_den] at hr hs
  rw [← s.num_div_den] at hs
  let m : ℤ := u.num ^ 4 + 3*e*u.num^2*u.den^2 + 3*(u.den : ℤ)^4
  have hm : (m : ℚ) = (u.num*u.den*r)^2 := by
    unfold m
    push_cast
    field_simp at hr
    linarith
  obtain ⟨w,hw⟩ := integralSq hm
  have hc := noCancellation he (reduced u) hw.symm
  have hw' : (w : ℚ)^2 = (u.num*u.den*r)^2 := by
    rw [hw] at hm
    exact_mod_cast hm
  have ht : (u.num^4 - 3*(u.den : ℤ)^4) * s.den =
      (u.num * u.den * w) * (2*s.num) ∨
      (u.num^4 - 3*(u.den : ℤ)^4) * s.den = (u.num * u.den * w) * (-(2*s.num)) := by
    field_simp at hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw' with h | h
    · left
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [h]
      linarith
    · right
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [h]
      linarith
  have hd : (u.num * u.den * w : ℤ) ∣ s.den := hc.dvd_of_dvd_mul_left
    (ht.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩))
  have hnat := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    mul_comm _ u.den, mul_assoc] at hnat
  have hvd := dvd_trans (dvd_mul_right _ _) hnat
  rcases (Nat.le_of_dvd s.pos hvd).lt_or_eq with h | h
  · exact .inl h
  right
  rw [← h] at hnat
  have h1 : u.num.natAbs * w.natAbs ∣ 1 := by
    apply Nat.dvd_of_mul_dvd_mul_left u.pos
    simpa only [mul_one] using hnat
  have hu := Nat.eq_one_of_dvd_one (dvd_trans (dvd_mul_right _ _) h1)
  have hw1 := Nat.eq_one_of_dvd_one (dvd_trans (dvd_mul_left _ _) h1)
  have hu2 : u.num ^ 2 = 1 := by
    have : u.num = 1 ∨ u.num = -1 := by omega
    rcases this with h' | h' <;> rw [h'] <;> norm_num
  have hw2 : w ^ 2 = 1 := by
    have : w = 1 ∨ w = -1 := by omega
    rcases this with h' | h' <;> rw [h'] <;> norm_num
  unfold m at hw
  rw [hw2, show u.num ^ 4 = 1 by rw [show 4 = 2*2 by rfl, pow_mul,hu2,one_pow], hu2] at hw
  have hev : e = -(u.den : ℤ)^2 := by
    apply mul_left_cancel₀ (show (u.den : ℤ)^2 ≠ 0 by positivity)
    linarith
  have hv0 := u.pos
  have hv1 : (u.den : ℤ)^2 = 1 := by
    rw [hev, neg_sq] at he
    nlinarith [sq_nonneg (u.den : ℤ)]
  constructor
  · rw [← u.num_div_den, div_pow, show (u.num : ℚ)^2 = 1 by exact_mod_cast hu2,
      show (u.den : ℚ)^2 = 1 by exact_mod_cast hv1, div_one]
  · rw [hev, hv1]
    norm_num

end Ufc
