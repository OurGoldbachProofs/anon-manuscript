import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

theorem reduced (x : ℚ) : IsCoprime x.num (x.den : ℤ) := by
  simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using x.reduced

theorem integralSq {m : ℤ} {x : ℚ} (h : (m : ℚ) = x ^ 2) : ∃ a : ℤ, m = a ^ 2 := by
  obtain ⟨a,ha⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (m : ℚ) from
    ⟨x, by simpa only [sq] using h⟩)
  exact ⟨a, by rw [sq, ha]⟩

theorem modThree {p t : ℤ} (h : t ^ 2 + p ^ 2 ≡ 0 [ZMOD 3]) : (3 : ℤ) ∣ p := by
  have hh : (t : ZMod 3) ^ 2 + (p : ZMod 3) ^ 2 = 0 := by
    have he := (ZMod.intCast_eq_intCast_iff (t ^ 2 + p ^ 2) 0 3).mpr h
    push_cast at he
    exact he
  have small : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → y = 0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd p 3).mp (small _ _ hh)

theorem copUnit {u : ℤ} (h : IsUnit u) {x : ℤ} : IsCoprime u x := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp h
  exact ⟨b,0, by simp [hb]⟩

theorem squareFraction {p q a b : ℤ} {x y z : ℚ}
    (hu : IsUnit b) (hpq : IsCoprime p q) (hp3 : ¬ (3 : ℤ) ∣ p)
    (hn : q ≠ 0) (hx : x = (p : ℚ) / q)
    (hxy : x * y = 3 * (b : ℚ)) (hz : z ^ 2 = x + y + 3 * (a : ℚ)) :
    ∃ t : ℚ, x = t ^ 2 := by
  have hp : p ≠ 0 := fun he => hp3 (he ▸ dvd_zero _)
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast hn
  have hpc : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hy : (p : ℚ) * y = 3 * b * q := by rw [hx, div_mul_eq_mul_div, div_eq_iff hq] at hxy; exact hxy
  let m := p ^ 2 + 3 * (b * q ^ 2 + a * p * q)
  have he : ((p * q * m : ℤ) : ℚ) = (p * q * z) ^ 2 := by
    unfold m
    push_cast
    rw [mul_pow, hz, hx]
    field_simp
    linear_combination -(q : ℚ) * hy
  obtain ⟨w,hw⟩ := integralSq he
  have cp : IsCoprime p m := by
    have h0 : IsCoprime p (3 * b * q ^ 2) :=
      ((Int.prime_three.coprime_iff_not_dvd.mpr hp3).symm.mul_right
        (copUnit hu).symm).mul_right hpq.pow_right
    have hm : m = 3 * b * q ^ 2 + p * (p + 3 * a * q) := by unfold m; ring
    rw [hm]
    exact h0.add_mul_left_right _
  have cq : IsCoprime q m := by
    have hm : m = p ^ 2 + q * (3 * b * q + 3 * a * p) := by unfold m; ring
    rw [hm]
    exact hpq.symm.pow_right.add_mul_left_right _
  obtain ⟨i, hi | hi⟩ := Int.sq_of_gcd_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp (cp.mul_left cq)) hw
  · refine ⟨(i : ℚ) / q, ?_⟩
    have hi' : (p : ℚ) * q = i ^ 2 := by exact_mod_cast hi
    rw [hx, div_pow, ← hi']
    field_simp
  · have hi0 : (i : ℚ) ≠ 0 := by
      exact_mod_cast (show i ≠ 0 by intro u; rw [u] at hi; exact mul_ne_zero hp hn (by simpa using hi))
    have hm : ((-m : ℤ) : ℚ) = ((w : ℚ) / i) ^ 2 := by
      rw [hi] at hw
      have ht : -(i : ℚ)^2 * m = w ^ 2 := by exact_mod_cast hw
      push_cast
      field_simp
      linear_combination ht
    obtain ⟨t,ht⟩ := integralSq hm
    apply (hp3 (modThree (t := t) ?_)).elim
    rw [Int.modEq_zero_iff_dvd, ← ht]
    exact ⟨-(b * q ^ 2 + a * p * q), by unfold m; ring⟩

theorem squareMember {x y z : ℚ} {a b : ℤ}
    (hu : IsUnit b) (hxy : x * y = 3 * (b : ℚ))
    (hz : z ^ 2 = x + y + 3 * (a : ℚ)) :
    (∃ t : ℚ, x = t ^ 2) ∨ (∃ t : ℚ, y = t ^ 2) := by
  by_cases hp : (3 : ℤ) ∣ x.num
  · right
    obtain ⟨k,hk⟩ := hp
    have hx : x ≠ 0 := by
      have hb : (b : ℚ) ≠ 0 := by exact_mod_cast hu.ne_zero
      exact left_ne_zero_of_mul (hxy ▸ (by positivity : (3 : ℚ) * b ≠ 0))
    have hk0 : k ≠ 0 := by
      intro u
      exact (Rat.num_ne_zero.mpr hx) (by rw [hk, u, mul_zero])
    have hc := reduced x
    rw [hk] at hc
    have hpq : IsCoprime (b * x.den : ℤ) k :=
      (copUnit hu).mul_left hc.of_mul_left_right.symm
    have ht := Int.prime_three.coprime_iff_not_dvd.mp
      (((copUnit hu).symm : IsCoprime (3 : ℤ) b).mul_right hc.of_mul_left_left)
    refine squareFraction hu hpq ht hk0 ?_ (by rw [mul_comm, hxy]) (by rw [add_comm y, hz])
    rw [← x.num_div_den, hk] at hxy
    have he : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    push_cast at hxy ⊢
    field_simp at hxy ⊢
    linarith
  · left
    exact squareFraction hu (reduced x) hp (by exact_mod_cast x.den_ne_zero)
      (by simpa using x.num_div_den.symm) hxy hz

end Ufc
