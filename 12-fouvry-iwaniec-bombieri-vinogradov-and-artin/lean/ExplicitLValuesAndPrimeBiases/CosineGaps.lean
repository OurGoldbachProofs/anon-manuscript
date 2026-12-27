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

namespace ExplicitLValuesAndPrimeBiases.CosineGaps

noncomputable def weight (u : ℝ) : ℝ :=
  if |u| < 1 then Real.cos (Real.pi * u / 2) else 0

theorem supported (u : ℝ) (h : weight u ≠ 0) : |u| < 1 := by
  by_contra hn
  exact h (by simp [weight, hn])

theorem windowPositive (u : ℝ) : 0 ≤ weight u := by
  unfold weight
  split
  · rename_i hu
    have h := abs_lt.mp hu
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · nlinarith only [Real.pi_pos, h.1]
    · nlinarith only [Real.pi_pos, h.2]
  · exact le_rfl

theorem witness {ι : Type} (s : Finset ι) (x c : ι → ℝ)
    (h : 0 < ∑ i ∈ s, c i * weight (x i)) : ∃ i ∈ s, |x i| < 1 := by
  by_contra hno
  apply h.ne'
  apply Finset.sum_eq_zero
  intro i hi
  have hx : ¬ |x i| < 1 := fun ht => hno ⟨i,hi,ht⟩
  simp [weight, hx]

theorem spectralIntegral (A J K h : ℝ) (ha : 0 ≤ A) (hh : 0 ≤ h) (hu : h ≤ 1 / 100000)
    (hj : J ≤ 1853 / 1000 + 16 * h) (hk : K ≤ 17) :
    (1 + 2 * h) * (J * A + K / 2) ≤ 371 / 200 * A + 9 := by
  have h₁ : J * A + K / 2 ≤ (1853 / 1000 + 16 / 100000) * A + 17 / 2 := by
    have h : J ≤ 1853 / 1000 + 16 / 100000 := by linarith
    linarith only [mul_le_mul_of_nonneg_right h ha, hk]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1 + 2 * h)).trans
  nlinarith only [ha, hu, mul_le_mul_of_nonneg_right hu ha]

theorem threshold (T L D : ℝ) (ht : 1 ≤ T) (hd : 0 ≤ D)
    (hl : 100000 * (1 + D) ≤ L) :
    371 / 200 * (D / 2 + T * (2 + L / 4) + 2) + 9 * T + 1 <
      93 / 200 * T * L := by
  nlinarith only [ht, hd, hl, mul_le_mul_of_nonneg_left hl (show 0 ≤ T by linarith),
    mul_nonneg (sub_nonneg.mpr ht) hd]

theorem removePowers (sum main zeros trivial ram powers B : ℝ)
    (eq : sum = main - zeros - trivial - ram - powers)
    (hz : |zeros| ≤ B) (hp : |trivial| + |ram| + |powers| ≤ 1)
    (h : B + 1 < main) : 0 < sum := by
  linarith only [eq, hz, hp, h, le_abs_self zeros, le_abs_self trivial,
    le_abs_self ram, le_abs_self powers]

theorem exponentCost (h T L p : ℝ) (hp : 0 < p) (hl : 0 < L) (ht : 0 < T)
    (width : h * p = 93 / 200 * T * L)
    (he : Real.exp (2 * h) - 1 ≤ 201 / 100 * h) :
    p ^ 2 * (Real.exp (2 * h) - 1) ≤ 15 / 16 * T * p * L := by
  have hb := mul_le_mul_of_nonneg_left he (sq_nonneg p)
  have hw := congrArg (fun y : ℝ => p * y) width
  linarith only [hb, hw, mul_pos (mul_pos ht hp) hl]

theorem massComparison :
    (1853 / 1000 + 16 / 100000 : ℚ) * (1 + 2 / 100000) < 371 / 200 ∧
    (371 / 200 : ℚ) / 4 < 93 / 200 ∧
    (201 / 100 : ℚ) * (93 / 200) < 15 / 16 ∧
    (4 : ℚ) / (15 / 16) = 64 / 15 := by
  decide +kernel

end ExplicitLValuesAndPrimeBiases.CosineGaps
