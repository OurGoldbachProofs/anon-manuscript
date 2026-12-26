import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CellMeans

theorem reciprocal_chord {u t : ℝ} (h : 0 ≤ u) (h' : u ≤ 1) (ht : 0 < t) :
    t / (t+u) ≤ 1-u/(t+1) := by
  field_simp
  nlinarith only [mul_nonneg h (sub_nonneg.mpr h')]

theorem product_to_sum {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    (∏ i ∈ s, (1-w i)) ≤ 1-(∑ i ∈ s, w i)+(∑ i ∈ s, w i)^2/2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have h0 := h i (Finset.mem_insert_self i t)
    have hp := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    nlinarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h0.2),
      mul_nonneg h0.1 (sq_nonneg (∑ j ∈ t, w j)), sq_nonneg (w i)]

theorem convex_slice {S R Y : ℝ} (hs : 0 ≤ S) (hr : S ≤ R) (hy : Y ≤ 1-S+S^2/2) :
    Y ≤ 1-(1-R/2)*S := by
  nlinarith only [hy, mul_nonneg hs (sub_nonneg.mpr hr)]

theorem splice {s t x y r : ℝ} (h : x < t) (h₃ : s < r) (h₄ : r < y) :
    s < r ∧ r < t ∨ x < r ∧ r < y := by
  by_cases b : r < t
  · exact Or.inl ⟨h₃,b⟩
  · exact Or.inr ⟨by linarith,h₄⟩

end CellMeans

#print axioms CellMeans.reciprocal_chord
#print axioms CellMeans.product_to_sum
#print axioms CellMeans.convex_slice
#print axioms CellMeans.splice
