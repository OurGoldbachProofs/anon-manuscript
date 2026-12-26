import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Averaging.Projection

variable {ι α : Type*}

/-- Squared norms after averaging directions. The weight is written as a square. -/
theorem projection (dirs : Finset ι) (freq : Finset α)
    (w : ι → ℝ) (b : ι → α → ℝ) (hit : ι → α → Prop)
    [∀ i x, Decidable (hit i x)]
    (cap budget : ℝ) (hc : 0 ≤ cap)
    (hz : ∀ i ∈ dirs, ∀ x ∈ freq, ¬hit i x → b i x = 0)
    (hm : ∀ x ∈ freq, (∑ i ∈ dirs, if hit i x then w i ^ 2 else 0) ≤ cap)
    (hb : (∑ i ∈ dirs, w i ^ 2 * (∑ x ∈ freq, b i x ^ 2)) ≤ budget) :
    (∑ x ∈ freq, (∑ i ∈ dirs, w i ^ 2 * b i x) ^ 2) ≤ cap * budget := by
  calc
    _ ≤ ∑ x ∈ freq, cap * ∑ i ∈ dirs, w i ^ 2 * b i x ^ 2 := by
      refine Finset.sum_le_sum fun x hx => ?_
      let f (i : ι) := if hit i x then w i else 0
      let g (i : ι) := w i * b i x
      have hfg : (∑ i ∈ dirs, w i ^ 2 * b i x) = ∑ i ∈ dirs, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases h : hit i x
        · simp only [f, g, h, ite_true, sq, mul_assoc]
        · simp [f, g, h, hz i hi x hx h]
      have hf : (∑ i ∈ dirs, f i ^ 2) ≤ cap := by
        convert hm x hx using 1
        exact Finset.sum_congr rfl fun i _ => by simp [f, ite_pow]
      rw [hfg]
      apply (Finset.sum_mul_sq_le_sq_mul_sq dirs f g).trans
      have hg : (∑ i ∈ dirs, g i ^ 2) = ∑ i ∈ dirs, w i ^ 2 * b i x ^ 2 :=
        Finset.sum_congr rfl fun _ _ => mul_pow _ _ _
      rw [hg]
      exact mul_le_mul_of_nonneg_right hf
        (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ hc
      simpa only [Finset.mul_sum] using hb

theorem disjoint_square (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    (∑ i ∈ s, f i)^2 = ∑ i ∈ s, (f i)^2 := by
  classical
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi, sq]
  exact fun j hj hji => h i hi j hj (Ne.symm hji)

theorem folded_square (s : Finset ι) (p f : ι → ℝ) (r : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ r)
    (hn : (∑ i ∈ s, p i * f i) = 1) :
    (∑ i ∈ s, p i * f i ^ 2) ≤ r := by
  calc
    _ ≤ ∑ i ∈ s, p i * f i * r := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hf i hi).2 (hf i hi).1) (hp i hi)
    _ = r := by rw [← Finset.sum_mul, hn, one_mul]

theorem mass_of_pairs (s : Finset ι) (w : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ w i)
    (hw : (∑ i ∈ s, w i) ≤ 1) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j) ≤ 1 := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_left hw (Finset.sum_nonneg h)).trans (by simpa using hw)

end ExactOddAsymptotic.Averaging.Projection
