import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Averaging.Incidence

variable {α β : Type*}

theorem gram (s : Finset α) (t : Finset β) (c : α → ℝ) (m : α → β → ℝ) :
    (∑ y ∈ t, (∑ i ∈ s, c i * m i y)^2) =
    ∑ i ∈ s, ∑ j ∈ s, c i * c j * ∑ y ∈ t, m i y * m j y := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring

theorem afterCauchy (s : Finset α) (t : Finset β) (c : α → ℝ)
    (m : α → β → ℝ) (b : β → ℝ) :
    (∑ i ∈ s, c i * ∑ y ∈ t, b y * m i y)^2 ≤
    (∑ y ∈ t, (b y)^2) *
    ∑ i ∈ s, ∑ j ∈ s, c i * c j * ∑ y ∈ t, m i y * m j y := by
  rw [← gram]
  have h : (∑ i ∈ s, c i * ∑ y ∈ t, b y * m i y) =
      ∑ y ∈ t, b y * ∑ i ∈ s, c i * m i y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem aligned (s : Finset α) (a : ℝ) :
    (∑ _i ∈ s, a)^2 = (s.card : ℝ) * ∑ _i ∈ s, a^2 := by
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem complementaryCounts (n w g : ℤ) :
    2*(n-w)-g + (2*w-n+g) = n ∧ 2*w-g+(n-2*w+g) = n ∧
    (n < 2*(n-w)-g ↔ g < n-2*w) := by omega

/-- The centered Walsh signs implement a permutation, including tensor powers
by multiplication of the one-coordinate identity. -/
theorem oneBit (a b t : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (ht : t = 1 ∨ t = -1) :
    1 + a * t * b = if a = t*b then 2 else 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ht with rfl | rfl <;>
    norm_num

end ExactOddAsymptotic.Averaging.Incidence
