import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExplicitLValuesAndPrimeBiases.FejerWindows

noncomputable def kernel (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.sin x / x) ^ 2

theorem nonneg (x : ℝ) : 0 ≤ kernel x := by
  unfold kernel
  split
  · norm_num
  · exact sq_nonneg _

theorem height (x : ℝ) : kernel x ≤ 1 := by
  unfold kernel
  split
  · exact le_rfl
  · rename_i h
    rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero h), one_mul]
    exact sq_le_sq.mpr Real.abs_sin_le_abs

theorem centralBand {x : ℝ} (hx : |x| ≤ 1) : 25 / 36 ≤ kernel x := by
  unfold kernel
  split
  · norm_num
  · rename_i hn
    have hp := abs_pos.mpr hn
    have ht : 5 / 6 ≤ Real.sin |x| / |x| := by
      rw [le_div_iff₀ hp]
      have hs := Real.sin_ge_sub_cube hp.le
      have hc : |x| ^ 2 ≤ 1 := by nlinarith only [hx, hp]
      nlinarith only [hs, mul_le_mul_of_nonneg_left hc hp.le]
    have hk : 5 / 6 ≤ Real.sin x / x := by
      rcases lt_or_gt_of_ne hn with h | h
      · rw [abs_of_neg h, Real.sin_neg, neg_div_neg_eq] at ht
        exact ht
      · rwa [abs_of_pos h] at ht
    nlinarith only [hk]

theorem windowMass {ι : Type} (s : Finset ι) (x : ι → ℝ) (B : ℝ)
    (inside : ∀ i ∈ s, |x i| ≤ 1) (mass : ∑ i ∈ s, kernel (x i) ≤ B) :
    (s.card : ℝ) ≤ 36 / 25 * B := by
  have h : ∑ _i ∈ s, (25 / 36 : ℝ) ≤ B :=
    (Finset.sum_le_sum (fun i hi => centralBand (inside i hi))).trans mass
  rw [Finset.sum_const, nsmul_eq_mul] at h
  linarith only [h]

theorem multiplicity {ι : Type} (s : Finset ι) (x : ι → ℝ) (B : ℝ)
    (atCentre : ∀ i ∈ s, x i = 0) (mass : ∑ i ∈ s, kernel (x i) ≤ B) :
    (s.card : ℝ) ≤ B := by
  have he : ∑ i ∈ s, kernel (x i) = ∑ _i ∈ s, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [atCentre i hi, kernel]
  simpa [he] using mass

noncomputable def minorant (a t : ℝ) : ℝ := (1 - t ^ 2) * kernel (a * t) ^ 2

theorem pointwiseMinorant (a t : ℝ) :
    minorant a t ≤ (if |t| < 1 then (1 : ℝ) else 0) := by
  unfold minorant
  split
  · have h : kernel (a * t) ^ 2 ≤ 1 := by
      nlinarith only [nonneg (a * t), height (a * t)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _))).trans h
  · rename_i hn
    have ht : 1 ≤ |t| := le_of_not_gt hn
    have hs := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) ht
    rw [abs_mul_abs_self] at hs
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [hs]) (sq_nonneg _)

noncomputable def integralRatio (a : ℝ) : ℝ := 2 / (3 * a) - 1 / (2 * a ^ 3)

theorem optimize (a : ℝ) (ha : 0 < a) : integralRatio a ≤ 8 / 27 := by
  unfold integralRatio
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (2 * a - 3)) (show 0 ≤ 4 * a + 3 by linarith)]

theorem optimum : integralRatio (3 / 2) = 8 / 27 := by
  unfold integralRatio
  norm_num

theorem zeroBudget (S conductor gamma primes poles L : ℝ) (hL : 0 < L)
    (h : L * S = conductor + gamma - 2 * primes + poles)
    (G P : ℝ) (hg : gamma ≤ G) (hp : -P ≤ primes) :
    S ≤ (conductor + G + 2 * P + poles) / L := by
  rw [le_div_iff₀ hL]
  linarith

end ExplicitLValuesAndPrimeBiases.FejerWindows
