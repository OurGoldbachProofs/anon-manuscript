module

public import QuarticAndSexticTwistsMordell.QstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open UniqueFactorizationMonoid

/-- The two normalized powers divide the original powers. Hence the radical
of the primitive triple divides |xyb|, with b = k/g. -/
theorem hallRadicalDvd {x y a b c : ℤ} (h : a * b * c ≠ 0)
    (ha : a ∣ x ^ 3) (hc : c ∣ y ^ 2) :
    radical (a * b * c).natAbs ∣ (x * y * b).natAbs := by
  apply (exists_dvd_pow_iff_radical_dvd (Int.natAbs_ne_zero.mpr h)).mp
  refine ⟨3, ?_⟩
  rw [← Int.natAbs_pow, Int.natAbs_dvd_natAbs, mul_pow, mul_pow,
    mul_right_comm a b c]
  exact mul_dvd_mul (mul_dvd_mul ha (hc.trans (pow_dvd_pow _ (by decide))))
    (dvd_pow_self _ (by decide))

theorem hallRadicalBound {x y k a b c : ℤ} {g : ℕ}
    (h : a * b * c ≠ 0) (hxyk : x * y * k ≠ 0)
    (ha : x ^ 3 = a * g) (hb : k = b * g) (hc : y ^ 2 = c * g) :
    ((radical (a * b * c).natAbs : ℕ) : ℝ) * g ≤
      (x.natAbs : ℝ) * y.natAbs * k.natAbs := by
  have hd := hallRadicalDvd h (show a ∣ x ^ 3 from ⟨g, ha⟩)
    (show c ∣ y ^ 2 from ⟨g, hc⟩)
  have he : (x * y * b).natAbs * g = (x * y * k).natAbs := by
    rw [hb, ← mul_assoc, Int.natAbs_mul _ (g : ℤ), Int.natAbs_natCast]
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr hxyk)
    (show radical (a * b * c).natAbs * g ∣ (x * y * k).natAbs by
      rw [← he]
      exact mul_dvd_mul hd (dvd_refl _))
  rw [Int.natAbs_mul _ k, Int.natAbs_mul x y] at bound
  exact_mod_cast bound

theorem hallWeighted {δ C U V R G B : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hG : 1 ≤ G) (hR : 0 ≤ R) (hB : R * G ≤ B)
    (h : max U V ≤ C * R ^ (1 + δ)) :
    max (U * G) (V * G) ≤ C * B ^ (1 + δ) := by
  have hG0 : 0 ≤ G := by linarith
  have hG' : G ≤ G ^ (1 + δ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hG (show (1 : ℝ) ≤ 1 + δ by linarith)
  rw [← max_mul_of_nonneg _ _ hG0]
  calc
    _ ≤ C * R ^ (1 + δ) * G := mul_le_mul_of_nonneg_right h hG0
    _ ≤ C * R ^ (1 + δ) * G ^ (1 + δ) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc, ← Real.mul_rpow hR hG0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hB (by positivity)) hC

/-- Primitive normalization includes common primes of x,y,k with no
loss in the exponent on |k|. -/
theorem hallHeight {δ C : ℝ} (hδ : 0 ≤ δ) (hA : EffectiveAbc δ C)
    {x y k : ℤ} (hk : k ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (he : y ^ 2 = x ^ 3 + k) :
    max ((x.natAbs : ℝ) ^ 3) ((y.natAbs : ℝ) ^ 2) ≤
      C * ((x.natAbs : ℝ) * y.natAbs * k.natAbs) ^ (1 + δ) := by
  obtain ⟨g, a, b, hg, hab, ha, hb⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right (x ^ 3) hk)
  have hc : y ^ 2 = (a + b) * g := by rw [he, ha, hb, add_mul]
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_mul] at ha
    exact pow_ne_zero 3 hx ha
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hb
    exact hk hb
  have hc0 : a + b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hc
    exact pow_ne_zero 2 hy hc
  have h : a * b * (a + b) ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb0) hc0
  have hxyk : x * y * k ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hk
  have hh := hallWeighted hδ (le_trans zero_le_one hA.1)
    (Nat.one_le_cast.mpr hg) (Nat.cast_nonneg _)
    (hallRadicalBound h hxyk ha hb hc) (hA.2 a b (a + b) rfl h hab)
  have eqX : (x.natAbs : ℝ) ^ 3 = (a.natAbs : ℝ) * g := by
    exact_mod_cast (show x.natAbs ^ 3 = a.natAbs * g by
      rw [← Int.natAbs_pow, ha, Int.natAbs_mul, Int.natAbs_natCast])
  have eqY : (y.natAbs : ℝ) ^ 2 = ((a + b).natAbs : ℝ) * g := by
    exact_mod_cast (show y.natAbs ^ 2 = (a + b).natAbs * g by
      rw [← Int.natAbs_pow, hc, Int.natAbs_mul, Int.natAbs_natCast])
  rw [eqX, eqY]
  exact hh

end QuarticAndSexticTwistsMordell

