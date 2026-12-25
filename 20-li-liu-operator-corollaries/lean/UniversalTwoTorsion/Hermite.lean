import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace UniversalTwoTorsion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

theorem orderedDistances (x : Fin k → E) :
    ∑ i, ∑ j, ‖x i - x j‖ ^ 2 =
      2 * ((k : ℝ) * ∑ i, ‖x i‖ ^ 2 - ‖∑ i, x i‖ ^ 2) := by
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem hermiteIdentity (x : Fin k → E) :
    (k : ℝ) * ∑ i, ‖x i‖ ^ 2 =
      (∑ i, ∑ j with i < j, ‖x i - x j‖ ^ 2) + ‖∑ i, x i‖ ^ 2 := by
  have split : ∑ i, ∑ j, ‖x i - x j‖ ^ 2 =
      (∑ i, ∑ j with i < j, ‖x i - x j‖ ^ 2) +
      (∑ i, ∑ j with j < i, ‖x i - x j‖ ^ 2) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  have hswap : (∑ i, ∑ j with j < i, ‖x i - x j‖ ^ 2) =
      ∑ i, ∑ j with i < j, ‖x i - x j‖ ^ 2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [norm_sub_rev]
  rw [hswap, orderedDistances] at split
  linarith only [split]

theorem hermitePacking (x : Fin k → E) (h : ∀ i j, i ≠ j → 1 ≤ ‖x i - x j‖ ^ 2) :
    (∑ i, (1 - 2 * ‖x i‖ ^ 2)) ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    simp
  have hsum : ∑ i : Fin k, ∑ j : Fin k, (1 - if j = i then (1 : ℝ) else 0) ≤
      ∑ i, ∑ j, ‖x i - x j‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : j = i
    · simp [hij]
    · simpa [hij] using h i j (Ne.symm hij)
  rw [orderedDistances] at hsum
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum ⊢
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by positivity)
  linarith only [hsum, sq_nonneg ‖∑ i, x i‖]

#print axioms hermiteIdentity
#print axioms hermitePacking
#print axioms orderedDistances

end UniversalTwoTorsion
