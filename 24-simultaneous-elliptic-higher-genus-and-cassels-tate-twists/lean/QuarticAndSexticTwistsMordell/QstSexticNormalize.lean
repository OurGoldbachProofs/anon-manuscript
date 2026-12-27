module
public import QuarticAndSexticTwistsMordell.QstSexticPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-- No nonunit sixth power divides this integer. -/
def sFree (k : ℤ) : Prop := ∀ d : ℤ, d ^ 6 ∣ k → d.natAbs = 1

def sSq (k : ℤ) : Prop := ∃ m : ℤ, k = m ^ 2

def sCu (k : ℤ) : Prop := ∃ m : ℤ, k = m ^ 3

lemma sRatInt {x : ℚ} {z : ℤ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = (z : ℚ)) :
    (x.num : ℚ) = x := by
  have hd := congrArg Rat.den hx
  rw [Rat.den_pow, Rat.den_intCast] at hd
  exact (Rat.den_eq_one_iff _).mp ((pow_eq_one_iff_of_nonneg (Nat.zero_le _) hn).mp hd)

lemma sFree_pow {z k : ℤ} (hf : sFree k) (hd : z ^ 6 ∣ k) : z ^ 6 = 1 := by
  rcases Int.natAbs_eq_iff.mp (hf z hd) with h | h <;> rw [h] <;> norm_num

lemma sFree_rat {t : ℚ} {k : ℤ} (hf : sFree k) (ht : t ^ 6 = (k : ℚ)) : k = 1 := by
  have he : t.num ^ 6 = k := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_pow, sRatInt (by decide) ht, ht]
  exact he.symm.trans (sFree_pow hf (by rw [he]))

lemma sFree_ratExceptional {t : ℚ} {k : ℤ} (hf : sFree k)
    (ht : t ^ 6 = (k : ℚ) / (-432)) : k = -432 := by
  have hd : t.den ^ 6 ∣ 432 := by
    have h := Rat.den_dvd k (-432)
    rw [Rat.divInt_eq_div, show ((-432 : ℤ) : ℚ) = -432 by norm_num, ← ht,
      Rat.den_pow, ← Int.natAbs_dvd_natAbs] at h
    exact h
  have hd1 : t.den = 1 := by
    have hd2 := Nat.le_of_dvd (by decide : 0 < 432) hd
    have hd3 : t.den < 3 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 6
      omega
    have hd4 := t.den_pos
    have hd5 : t.den ≠ 2 := by
      intro he
      rw [he] at hd
      exact (by decide : ¬ (2 : ℕ)^6 ∣ 432) hd
    omega
  have he : k = t.num ^ 6 * (-432) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [(Rat.den_eq_one_iff _).mp hd1]
    exact ((eq_div_iff (by norm_num : (-432 : ℚ) ≠ 0)).mp ht).symm
  have h6 := sFree_pow (z := t.num) hf ⟨_, he⟩
  rw [he, h6, one_mul]

lemma sNormalMinus {x y : ℚ} {k : ℤ} (hk : k ≠ 0) (hf : sFree k)
    (he : y ^ 2 = x ^ 3 + (k : ℚ)) (hx : x ^ 3 = -4 * (k : ℚ)) :
    k = -432 ∧ x = 12 := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have hy : y ^ 2 = -3 * (k : ℚ) := by linarith
  have ht : (y / (3 * x)) ^ 6 = (k : ℚ) / (-432) := by
    rw [div_pow, mul_pow, show y ^ 6 = (y ^ 2) ^ 3 by ring, hy,
      show x ^ 6 = (x ^ 3) ^ 2 by ring, hx]
    field_simp
    ring
  have h := sFree_ratExceptional hf ht
  refine ⟨h, Odd.pow_injective (show Odd 3 by decide) ?_⟩
  dsimp only
  rw [hx, h]
  norm_num

lemma sNormalPlus {x y : ℚ} {k : ℤ} (hk : k ≠ 0) (hf : sFree k)
    (he : y ^ 2 = x ^ 3 + (k : ℚ)) (hx : x ^ 3 = 8 * (k : ℚ)) :
    k = 1 ∧ x = 2 := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have hy : y ^ 2 = 9 * (k : ℚ) := by linarith
  have ht : (2 * y / (3 * x)) ^ 6 = (k : ℚ) := by
    rw [div_pow, mul_pow, mul_pow, show y ^ 6 = (y ^ 2) ^ 3 by ring, hy,
      show x ^ 6 = (x ^ 3) ^ 2 by ring, hx]
    field_simp
    ring
  have h := sFree_rat hf ht
  refine ⟨h, Odd.pow_injective (show Odd 3 by decide) ?_⟩
  dsimp only
  rw [hx, h]
  norm_num

lemma sSqCu {k : ℤ} (hk : k ≠ 0) (hf : sFree k) (hs : sSq k) (hc : sCu k) :
    k = 1 := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨n, hn⟩ := hc
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  apply sFree_rat (t := (m : ℚ) / n) hf
  rw [div_pow, show (m : ℚ) ^ 6 = ((m : ℚ) ^ 2) ^ 3 by ring,
    show (n : ℚ) ^ 6 = ((n : ℚ) ^ 3) ^ 2 by ring,
    ← Int.cast_pow, ← Int.cast_pow n, ← hm, ← hn]
  field_simp

lemma sExceptional_not_sq : ¬ sSq (-432) := by
  rintro ⟨m, hm⟩
  nlinarith [sq_nonneg m]

lemma sExceptional_not_cu : ¬ sCu (-432) := by
  rintro ⟨m, hm⟩
  have hp := Odd.strictMono_pow (R := ℤ) (show Odd 3 by decide)
  have h₁ : (-8 : ℤ) < m := hp.lt_iff_lt.mp (by omega)
  have h₂ : m < (-7 : ℤ) := hp.lt_iff_lt.mp (by omega)
  omega

lemma sCu_squarefree {k m : ℤ} (hf : sFree k) (h : k = m ^ 3) : Squarefree m := by
  intro d hd
  rw [Int.isUnit_iff_natAbs_eq]
  apply hf
  rw [h, show d ^ 6 = (d * d) ^ 3 by ring]
  exact pow_dvd_pow_of_dvd hd 3

lemma sSq_cubefree {k m : ℤ} (hf : sFree k) (h : k = m ^ 2) :
    ∀ d : ℤ, d ^ 3 ∣ m → d.natAbs = 1 := by
  intro d hd
  apply hf
  rw [h, show d ^ 6 = (d ^ 3) ^ 2 by ring]
  exact pow_dvd_pow_of_dvd hd 2

lemma sCu_of_y_zero {x y : ℚ} {k : ℤ} (he : y ^ 2 = x ^ 3 + (k : ℚ)) (hy : y = 0) :
    sCu k ∧ (-x) ^ 3 = (k : ℚ) := by
  have ht : (-x) ^ 3 = (k : ℚ) := by rw [hy] at he; linarith
  refine ⟨⟨(-x).num, ?_⟩, ht⟩
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_pow, sRatInt (by decide) ht, ht]

lemma sSq_of_x_zero {x y : ℚ} {k : ℤ} (he : y ^ 2 = x ^ 3 + (k : ℚ)) (hx : x = 0) :
    sSq k := by
  have ht : y ^ 2 = (k : ℚ) := by rw [hx] at he; simpa using he
  refine ⟨y.num, ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_pow, sRatInt (by decide) ht, ht]

open WeierstrassCurve.Affine

/-- A complete affine list parametrized by the integral power witnesses. -/
theorem sTorsion_list {k : ℤ} (hk : k ≠ 0) (hf : sFree k) {x y : ℚ}
    (h : (sCurve k).Nonsingular x y) :
    IsOfFinAddOrder (Point.some x y h) ↔
      (sCu k ∧ (-x) ^ 3 = (k : ℚ)) ∨ (sSq k ∧ x = 0) ∨
      (k = -432 ∧ x = 12) ∨ (k = 1 ∧ x = 2) := by
  rw [sTorsion_iff hk h]
  have he := sEquation h
  constructor
  · rintro (hy | hx | ha | hb)
    · exact .inl (sCu_of_y_zero he hy)
    · exact .inr (.inl ⟨sSq_of_x_zero he hx, hx⟩)
    · exact .inr (.inr (.inl (sNormalMinus hk hf he ha)))
    · exact .inr (.inr (.inr (sNormalPlus hk hf he hb)))
  · rintro (⟨_, hx⟩ | ⟨_, hx⟩ | ⟨hk', hx⟩ | ⟨hk', hx⟩)
    · left
      nlinarith
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl (by rw [hx, hk']; norm_num)))
    · exact .inr (.inr (.inr (by rw [hx, hk']; norm_num)))

end QuarticAndSexticTwistsMordell

