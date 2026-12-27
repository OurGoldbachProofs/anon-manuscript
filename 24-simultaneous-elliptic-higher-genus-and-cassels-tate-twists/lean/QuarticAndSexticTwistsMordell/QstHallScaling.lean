module

public import QuarticAndSexticTwistsMordell.QstHallObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open UniqueFactorizationMonoid

theorem hallScaling (d : ℤ) {x y k : ℤ} (he : y ^ 2 = x ^ 3 + k) :
    (d ^ 3 * y) ^ 2 = (d ^ 2 * x) ^ 3 + d ^ 6 * k := by
  rw [mul_pow, he]
  ring

theorem hallScalingIff {d : ℤ} (hd : d ≠ 0) (x y k : ℤ) :
    (d ^ 3 * y) ^ 2 = (d ^ 2 * x) ^ 3 + d ^ 6 * k ↔ y ^ 2 = x ^ 3 + k := by
  refine ⟨fun h => ?_, hallScaling d⟩
  apply mul_left_cancel₀ (pow_ne_zero 6 hd)
  linear_combination h

/-- Integral points on the scaled model need not be integral on the
model with sixth powers removed. -/
theorem hallInverseScalingWall :
    PowerFree 6 11 ∧ (∀ x y : ℤ, y ^ 2 ≠ x ^ 3 + 11) ∧
    (19 : ℤ) ^ 2 = (-7) ^ 3 + 2 ^ 6 * 11 ∧
    ((19 : ℚ) / 8) ^ 2 = (-7 / 4) ^ 3 + 11 := by
  refine ⟨⟨by decide, ?_⟩, ?_, by decide, by norm_num⟩
  · intro p hp hd
    have hlo : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hle := (pow_le_pow_left₀ (by decide) hlo 6).trans (Int.le_of_dvd (by decide) hd)
    norm_num at hle
  · intro x y
    exact hallNoIntegral (-3) (by decide) 1 x y

theorem hallRadicalPower (m n : ℕ) (hd : 2 ∣ m) :
    radical (2 ^ n * m) = radical m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, radical_mul_of_dvd (dvd_mul_of_dvd_right hd _), ih]

/-- Even the radical of the entire triple can stay fixed while both
coordinates grow. -/
theorem hallSupportWall (B : ℕ) :
    ∃ x y k : ℤ, y ^ 2 = x ^ 3 + k ∧ k ≠ 0 ∧ ¬PowerFree 6 k ∧
    radical k.natAbs = radical (2 : ℕ) ∧
    radical (x ^ 3 * y ^ 2 * k).natAbs = radical (3 ^ 3 * 5 ^ 2 * 2 : ℕ) ∧
    B < x.natAbs ∧ B < y.natAbs := by
  let d : ℤ := 2 ^ (B + 1)
  have hd : d ≠ 0 := by unfold d; positivity
  have hd2 : (2 : ℤ) ∣ d := dvd_pow_self _ (by omega : B + 1 ≠ 0)
  have hn : d.natAbs = 2 ^ (B + 1) := by unfold d; rw [Int.natAbs_pow]; rfl
  have hB : B < d.natAbs := hn.symm ▸ (show B < 2 ^ (B + 1) by
    exact (Nat.lt_succ_self _).trans Nat.lt_two_pow_self)
  refine ⟨d ^ 2 * 3, d ^ 3 * 5, d ^ 6 * (-2), hallScaling d (by decide),
    mul_ne_zero (pow_ne_zero _ hd) (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact h.2 2 Nat.prime_two (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd2 6) _)
  · rw [Int.natAbs_mul, Int.natAbs_pow, hn, ← pow_mul]
    exact hallRadicalPower 2 _ (dvd_refl _)
  · rw [show (d ^ 2 * 3) ^ 3 * (d ^ 3 * 5) ^ 2 * (d ^ 6 * -2) =
        d ^ 18 * (3 ^ 3 * 5 ^ 2 * -2) by ring,
      Int.natAbs_mul, Int.natAbs_pow, hn, ← pow_mul]
    exact hallRadicalPower _ _ (by decide)
  · rw [Int.natAbs_mul, Int.natAbs_pow]
    have he := hB.trans_le (Nat.le_pow (by decide : 0 < 2))
    change B < d.natAbs ^ 2 * 3
    omega
  · rw [Int.natAbs_mul, Int.natAbs_pow]
    have he := hB.trans_le (Nat.le_pow (by decide : 0 < 3))
    change B < d.natAbs ^ 3 * 5
    omega

end QuarticAndSexticTwistsMordell

