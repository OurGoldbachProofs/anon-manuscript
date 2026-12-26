import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SurvivalProfile

open Finset

theorem chord_step {ι : Type} (s : Finset ι) (F : ℝ → ℝ)
    (cv : ConvexOn ℝ Set.univ F) {x a : ℝ} (ha : 0 < a)
    (y : ι → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ a) (ht : ∑ i ∈ s, y i = x) :
    a * ∑ i ∈ s, F (x-y i) ≤
      x * F (x-a) + ((s.card : ℝ)*a-x)*F x := by
  have h : ∀ i ∈ s, a * F (x-y i) ≤ y i * F (x-a) + (a-y i)*F x := by
    intro i hi
    obtain ⟨h0,h1⟩ := hy i hi
    have hh := cv.2 (Set.mem_univ (x-a)) (Set.mem_univ x)
      (div_nonneg h0 ha.le) (div_nonneg (sub_nonneg.mpr h1) ha.le)
      (by field_simp; ring)
    simp only [smul_eq_mul] at hh
    rw [show y i / a * (x-a) + (a-y i)/a*x = x-y i by field_simp; ring] at hh
    rw [mul_comm a]
    apply (le_div_iff₀ ha).mp
    convert hh using 1
    field_simp
  have r := sum_le_sum h
  rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib,
    sum_const, nsmul_eq_mul, ht] at r
  exact r

theorem interpolation (q r u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    u*(1-u)*(q-r) ≤ max (q-r) 0 / 4 := by
  by_cases h : r ≤ q
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (2*u-1))]
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu (sub_nonneg.mpr hv)) (show q-r ≤ 0 by linarith)]

theorem reciprocal_squares {u w a : ℝ} (h : w * (u+a) = 1) :
    w*w*u = w-a*w*w ∧ w*w*(u*u+a*u) = w*u := by
  constructor
  · linear_combination w * h
  · linear_combination w*u * h

theorem use_signed_budget {q b lo hi : ℝ} (h1 : lo ≤ b) (h2 : b ≤ hi) :
    min (q*lo) (q*hi) ≤ q*b := by
  rcases le_total q 0 with h | h
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_left h2 h)
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left h1 h)

end SurvivalProfile

#print axioms SurvivalProfile.chord_step
#print axioms SurvivalProfile.interpolation
#print axioms SurvivalProfile.reciprocal_squares
#print axioms SurvivalProfile.use_signed_budget
