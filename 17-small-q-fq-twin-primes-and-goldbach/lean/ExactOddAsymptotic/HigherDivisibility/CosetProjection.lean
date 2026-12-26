import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.HigherDivisibility

open Finset

variable {ι κ : Type}

theorem weighted_schwarz (s : Finset ι) (w f : ι → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (f i)^2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (w i * (f i)^2 * w j + w i * (w j * (f j)^2) -
         2 * (w i * f i * (w j * f j))) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    nlinarith only [mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
      (sq_nonneg (f i - f j))]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at h
  linarith

/-- The frequency-dependent mask is applied before summing energies. -/
theorem masked_energy (s : Finset ι) (t : Finset κ) (w : ι → ℚ)
    (u f : ι → κ → ℚ) (m : ℚ) (hm : 0 ≤ m)
    (hu : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ u i j)
    (hw : ∀ i ∈ s, ∀ j ∈ t, u i j ≤ w i)
    (cap : ∀ j ∈ t, ∑ i ∈ s, u i j ≤ m) :
    (∑ j ∈ t, (∑ i ∈ s, u i j * f i j)^2) ≤
      m * ∑ i ∈ s, w i * ∑ j ∈ t, (f i j)^2 := by
  simp only [mul_sum]
  rw [sum_comm (s := s) (t := t)]
  refine sum_le_sum fun j hj => ?_
  refine (weighted_schwarz s (fun i => u i j) (fun i => f i j)
    (fun i hi => hu i hi j hj)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul (cap j hj) _ _ hm
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi j hj) (sq_nonneg _)
  · exact sum_nonneg fun i hi => mul_nonneg (hu i hi j hj) (sq_nonneg _)

theorem disjoint_square (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    (∑ i ∈ s, f i)^2 = ∑ i ∈ s, (f i)^2 := by
  rw [pow_two, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, sum_eq_single_of_mem i hi, pow_two]
  exact fun j hj hji => h i hi j hj (Ne.symm hji)

theorem coset_cancellation (r z m b : ℚ)
    (hm : m ≤ r*z) (h : r*b = 1) (hb : 0 ≤ b) : m*b ≤ z := by
  calc
    _ ≤ (r*z)*b := mul_le_mul_of_nonneg_right hm hb
    _ = z := by rw [mul_right_comm, h, one_mul]

theorem common_target (x y x' y' a b c d : ℚ)
    (hy : y ≠ 0) (hy' : y' ≠ 0)
    (h : a*d-b*c ≠ 0)
    (hx : (a*x+b) * (c*x'+d) = (a*x'+b) * (c*x+d))
    (h₁ : y = c*x+d) (h₂ : y' = c*x'+d) :
    x = x' ∧ c*x+d ≠ 0 ∧ c*x'+d ≠ 0 := by
  have hz : (a*d-b*c)*(x-x') = 0 := by linarith only [hx]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h), h₁ ▸ hy, h₂ ▸ hy'⟩

end ExactOddAsymptotic.HigherDivisibility
