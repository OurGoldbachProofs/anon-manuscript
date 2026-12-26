import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LayerCells

open Finset

theorem dual_row {ι : Type} (s : Finset ι) (A w y : ι → ℝ)
    (h : ∀ i ∈ s, A i ≤ 0) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, w i * A i ≤ ∑ i ∈ s, (w i - y i) * A i := by
  refine sum_le_sum fun i hi => ?_
  rw [sub_mul]
  linarith [mul_nonpos_of_nonneg_of_nonpos (hy i hi) (h i hi)]

theorem dual_columns {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (A : ι → κ → ℝ) (v : ι → ℝ) (x : κ → ℝ)
    (hx : ∀ j ∈ t, |x j| ≤ 6) :
    ∑ i ∈ s, v i * (1 + ∑ j ∈ t, A i j * x j) ≤
      ∑ i ∈ s, v i + 6 * ∑ j ∈ t, |∑ i ∈ s, v i * A i j| := by
  simp only [mul_add, mul_one, mul_sum, sum_add_distrib, ← mul_assoc]
  rw [sum_comm (s := s) (t := t)]
  refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  rw [← sum_mul, mul_comm (6 : ℝ)]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j hj) (abs_nonneg _)

theorem unit_exchange {x y a b : ℝ} (h : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) : x*(y+a+b) ≤ (x+a)*(y+b) := by
  nlinarith [mul_nonneg ha (sub_nonneg.mpr h), mul_nonneg ha hb]

theorem cell_average (a b : ℝ) : a*b ≤ ((a+b)/2)^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem overlap {r b e : ℝ} (h1 : b < r) (h2 : r < e) :
    2+r-e < 2 ∧ 2-r+b < 2 := by constructor <;> linarith

end LayerCells

#print axioms LayerCells.dual_row
#print axioms LayerCells.dual_columns
#print axioms LayerCells.unit_exchange
#print axioms LayerCells.cell_average
#print axioms LayerCells.overlap
