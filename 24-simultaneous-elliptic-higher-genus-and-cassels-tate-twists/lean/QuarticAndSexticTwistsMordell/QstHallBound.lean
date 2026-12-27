module

public import QuarticAndSexticTwistsMordell.QstHallRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-- Loss in abc for a requested loss ε in the x-coordinate. -/
noncomputable def hallDelta (ε : ℝ) : ℝ := ε / (12 + 5 * ε)

theorem hallDeltaSpec {ε : ℝ} (hε : 0 < ε) :
    0 < hallDelta ε ∧ 0 < 1 - 5 * hallDelta ε ∧
    (1 + hallDelta ε) * (1 - 5 * hallDelta ε)⁻¹ = 1 + ε / 2 := by
  unfold hallDelta
  have hd : 0 < 12 + 5 * ε := by positivity
  have hi : 1 - 5 * (ε / (12 + 5 * ε)) = 12 / (12 + 5 * ε) := by
    field_simp
    ring
  rw [hi]
  refine ⟨by positivity, by positivity, ?_⟩
  field_simp
  ring

noncomputable def hallConstant (ε C : ℝ) : ℝ :=
  C ^ (1 - 5 * hallDelta ε)⁻¹

/-- Cancellation of the fifth power against the sixth power is legitimate
because the height variable t is strictly positive. -/
theorem hallCancel {t K C δ : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (h : t ^ 6 ≤ C * (t ^ 5 * K) ^ (1 + δ)) :
    t ^ (1 - 5 * δ) ≤ C * K ^ (1 + δ) := by
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ht (5 * (1 + δ)))
  rw [← Real.rpow_add ht, show 1 - 5 * δ + 5 * (1 + δ) = ((6 : ℕ) : ℝ) by norm_num; ring,
    Real.rpow_natCast]
  rw [Real.mul_rpow (by positivity) hK, ← Real.rpow_natCast_mul ht.le] at h
  norm_num at h
  convert h using 1
  ring

theorem hallRootBound {t K C ε : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (h : t ^ 6 ≤ C * (t ^ 5 * K) ^ (1 + hallDelta ε)) :
    t ≤ hallConstant ε C * K ^ (1 + ε / 2) := by
  obtain ⟨_, hd, he⟩ := hallDeltaSpec hε
  have hh := (Real.le_rpow_inv_iff_of_pos ht.le (by positivity) hd).mpr (hallCancel ht hK h)
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hK, he] at hh
  exact hh

theorem hallRealBounds {X Y K C ε : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hK : 1 ≤ K) (hC : 1 ≤ C) (hε : 0 < ε)
    (h : max (X ^ 3) (Y ^ 2) ≤ K ∨
      max (X ^ 3) (Y ^ 2) ≤ C * (X * Y * K) ^ (1 + hallDelta ε)) :
    X ≤ (hallConstant ε C) ^ 2 * K ^ (2 + ε) ∧
    Y ≤ (hallConstant ε C) ^ 3 * K ^ (3 + 3 * ε / 2) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hd := (hallDeltaSpec hε).1
  let H := max 1 (max (X ^ 3) (Y ^ 2))
  have hH : 1 ≤ H := le_max_left _ _
  let t : ℝ := H ^ (((6 : ℕ) : ℝ)⁻¹)
  have ht : 1 ≤ t := Real.one_le_rpow hH (by positivity)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ht6 : t ^ 6 = H := Real.rpow_inv_natCast_pow (zero_le_one.trans hH) (by decide)
  have hx : X ≤ t ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
    rw [← pow_mul, show 2 * 3 = 6 by rfl, ht6]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hy : Y ≤ t ^ 3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [← pow_mul, show 3 * 2 = 6 by rfl, ht6]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hsmall : K ≤ C * (t ^ 5 * K) ^ (1 + hallDelta ε) := by
    have htK : K ≤ t ^ 5 * K := le_mul_of_one_le_left hK0 (one_le_pow₀ ht)
    have hpow : t ^ 5 * K ≤ (t ^ 5 * K) ^ (1 + hallDelta ε) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (hK.trans htK)
        (show (1 : ℝ) ≤ 1 + hallDelta ε by linarith)
    exact (htK.trans hpow).trans (le_mul_of_one_le_left (by positivity) hC)
  have hlarge : t ^ 6 ≤ C * (t ^ 5 * K) ^ (1 + hallDelta ε) := by
    rw [ht6]
    refine max_le (hK.trans hsmall) ?_
    rcases h with hs | hl
    · exact hs.trans hsmall
    refine hl.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right ?_ hK0) (by positivity)) hC0)
    rw [show t ^ 5 = t ^ 2 * t ^ 3 by ring]
    exact mul_le_mul hx hy hY (by positivity)
  have hb := hallRootBound ht0 hK0 hC0 hε hlarge
  constructor
  · apply hx.trans
    have hx' := pow_le_pow_left₀ ht0.le hb 2
    rw [mul_pow, ← Real.rpow_mul_natCast hK0,
      show (1 + ε / 2) * ((2 : ℕ) : ℝ) = 2 + ε by norm_num; ring] at hx'
    exact hx'
  · apply hy.trans
    have hy' := pow_le_pow_left₀ ht0.le hb 3
    rw [mul_pow, ← Real.rpow_mul_natCast hK0,
      show (1 + ε / 2) * ((3 : ℕ) : ℝ) = 3 + 3 * ε / 2 by norm_num; ring] at hy'
    exact hy'

/-- Uniform Hall bounds with explicit constants. The use of the maximum
of the two heights accommodates negative x without a sign restriction. -/
theorem hallCeiling {ε C : ℝ} (hε : 0 < ε) (hA : EffectiveAbc (hallDelta ε) C)
    {x y k : ℤ} (hk : k ≠ 0) (he : y ^ 2 = x ^ 3 + k) :
    (x.natAbs : ℝ) ≤ (hallConstant ε C) ^ 2 * (k.natAbs : ℝ) ^ (2 + ε) ∧
    (y.natAbs : ℝ) ≤ (hallConstant ε C) ^ 3 * (k.natAbs : ℝ) ^ (3 + 3 * ε / 2) := by
  apply hallRealBounds (by positivity) (by positivity)
    (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hk)) hA.1 hε
  by_cases hx : x = 0
  · left
    subst x
    have hh : y ^ 2 = k := by simpa using he
    apply max_le
    · simp
    · exact_mod_cast (show y.natAbs ^ 2 ≤ k.natAbs by rw [← Int.natAbs_pow, hh])
  by_cases hy : y = 0
  · left
    subst y
    have hh : x ^ 3 = -k := by linarith
    apply max_le
    · exact_mod_cast (show x.natAbs ^ 3 ≤ k.natAbs by
        rw [← Int.natAbs_pow, hh, Int.natAbs_neg])
    · simp
  exact Or.inr (hallHeight (hallDeltaSpec hε).1.le hA hk hx hy he)

theorem hallSexticCeiling {ε C : ℝ} (hε : 0 < ε) (hA : EffectiveAbc (hallDelta ε) C)
    {x y k : ℤ} (hk : PowerFree 6 k) (he : y ^ 2 = x ^ 3 + k) :
    (x.natAbs : ℝ) ≤ (hallConstant ε C) ^ 2 * (k.natAbs : ℝ) ^ (2 + ε) ∧
    (y.natAbs : ℝ) ≤ (hallConstant ε C) ^ 3 * (k.natAbs : ℝ) ^ (3 + 3 * ε / 2) :=
  hallCeiling hε hA hk.1 he

end QuarticAndSexticTwistsMordell

