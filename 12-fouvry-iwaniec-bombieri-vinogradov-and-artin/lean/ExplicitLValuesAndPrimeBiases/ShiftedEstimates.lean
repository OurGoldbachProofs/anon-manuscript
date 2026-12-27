import ExplicitLValuesAndPrimeBiases.SpectralMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExplicitLValuesAndPrimeBiases.ShiftedEstimates

theorem removeCentralPole (W r H P T e k d : ℝ) (hs : 4 * k < 1)
    (identity : (W + 4 * r) / 2 = H - P + 2 * r * k + e + T)
    (h : |e| ≤ 2 * k * W) (ht : T ≤ d) :
    W ≤ 2 * (H + d - P - 2 * r + 2 * r * k) / (1 - 4 * k) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - 4 * k)]
  linarith only [identity, h, ht, le_abs_self e]

theorem localToGlobal {ι : Type} (s : Finset ι) (m l w : ι → ℝ)
    (C d L W J : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ d) (hl : 0 < L)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∀ i ∈ s, L * m i ≤ C + d * l i)
    (hs : ∑ i ∈ s, w i ≤ W) (hj : ∑ i ∈ s, w i * l i ≤ J) :
    ∑ i ∈ s, m i * w i ≤ (C * W + d * J) / L := by
  rw [le_div_iff₀ hl, Finset.sum_mul]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hs hc)
    (mul_le_mul_of_nonneg_left hj hd))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_right (hm i hi) (hw i hi)]

theorem noCollisionNeeded {ι : Type} (s : Finset ι) (a m v : ι → ℝ)
    (h : ∀ i ∈ s, m i ^ 2 ≤ v i) :
    ((∑ i ∈ s, a i * m i) / 2) ^ 2 ≤
      (s.card : ℝ) * (∑ i ∈ s, a i ^ 2 * v i) / 4 := by
  have hc := SpectralMass.collisionCost s (fun _ => 1) (fun i => a i * m i)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)

theorem orderZeroOfEven (r j : ℕ) (hs : r = 2 * j) (hu : (r : ℝ) < 2) : r = 0 := by
  have he : r < 2 := by exact_mod_cast hu
  omega

theorem rationalThresholds :
    (1911437 / 1000000 : ℚ) < 2 ∧
    (897350 / 1000000 : ℚ) < 1 ∧
    (3795385 / 1000000 : ℚ) < 3 ^ 2 ∧
    (7685249 / 1000000 : ℚ) < 5 ^ 2 ∧
    (15594091 / 1000000 : ℚ) < 7 ^ 2 ∧
    (11109868820 / 1000000 : ℚ) > 55 ^ 2 ∧
    (1 / 8 : ℚ) ^ 2 / ((1 / 8) ^ 2 + 1) = 1 / 65 ∧
    (1 / 65 : ℚ) < 1 / 5 := by
  decide +kernel

end ExplicitLValuesAndPrimeBiases.ShiftedEstimates
