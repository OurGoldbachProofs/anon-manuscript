import LogRankSignedRectangleAndTensorSystems.LrsBase
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {I : Type} [Fintype I]

noncomputable def meanOf (μ f : I → ℝ) : ℝ := ∑ i, μ i * f i

theorem meanOf_mono {μ f g : I → ℝ} (hp : ∀ i, 0 ≤ μ i)
    (h : ∀ i, f i ≤ g i) : meanOf μ f ≤ meanOf μ g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

theorem meanOf_const {μ : I → ℝ} (hm : ∑ i, μ i = 1) (a : ℝ) :
    meanOf μ (fun _ => a) = a := by
  unfold meanOf
  rw [← Finset.sum_mul, hm, one_mul]

theorem meanOf_add (μ f g : I → ℝ) :
    meanOf μ (fun i => f i + g i) = meanOf μ f + meanOf μ g := by
  simp only [meanOf, mul_add, Finset.sum_add_distrib]

theorem meanOf_sub (μ f g : I → ℝ) :
    meanOf μ (fun i => f i - g i) = meanOf μ f - meanOf μ g := by
  simp only [meanOf, mul_sub, Finset.sum_sub_distrib]

theorem meanOf_scale (μ f : I → ℝ) (a : ℝ) :
    meanOf μ (fun i => a * f i) = a * meanOf μ f := by
  unfold meanOf
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem meanOf_cs {μ : I → ℝ} (hp : ∀ i, 0 ≤ μ i) (f g : I → ℝ) :
    meanOf μ (fun i => f i * g i) ^ 2 ≤
    meanOf μ (fun i => f i ^ 2) * meanOf μ (fun i => g i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (μ i) * f i) (fun i => Real.sqrt (μ i) * g i)
  have hr : ∀ i, Real.sqrt (μ i) * f i * (Real.sqrt (μ i) * g i) =
      μ i * (f i * g i) := by
    intro i
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hp i)]
  simp only [hr, mul_pow, Real.sq_sqrt (hp _)] at h
  exact h

theorem meanOf_product_bound {μ : I → ℝ} (hp : ∀ i, 0 ≤ μ i)
    {f g : I → ℝ} {a b w : ℝ} (hw : 0 ≤ w)
    (hf : meanOf μ (fun i => f i ^ 2) ≤ a) (hg : meanOf μ (fun i => g i ^ 2) ≤ b)
    (hab : a * b ≤ w ^ 2) :
    |meanOf μ (fun i => f i * g i)| ≤ w := by
  have h₁ : 0 ≤ meanOf μ (fun i => f i ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have h₂ : 0 ≤ meanOf μ (fun i => g i ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) hw).mp
  rw [sq_abs]
  exact (meanOf_cs hp f g).trans ((mul_le_mul hf hg h₂ (h₁.trans hf)).trans hab)

theorem meanOf_first_bound {μ f : I → ℝ} (hp : ∀ i, 0 ≤ μ i)
    (hm : ∑ i, μ i = 1) {a : ℝ} (ha : 0 ≤ a) (hf : meanOf μ (fun i => f i ^ 2) ≤ a ^ 2) :
    |meanOf μ f| ≤ a := by
  have h₁ : meanOf μ (fun _ => (1 : ℝ) ^ 2) ≤ 1 := by rw [meanOf_const hm, one_pow]
  simpa only [mul_one] using meanOf_product_bound hp ha hf h₁ (by rw [mul_one])

end LogRankSignedRectangleAndTensorSystems
