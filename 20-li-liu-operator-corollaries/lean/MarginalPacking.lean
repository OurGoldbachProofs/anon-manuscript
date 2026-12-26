import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MarginalPacking

/-- Each row uses nonnegative prices, possibly with repeated incidence.
    The total weighted demand is bounded by the price of the capacity vector. -/
theorem weakDuality {ι κ : Type} (rows : Finset ι) (cols : Finset κ)
    (flow reward : ι → ℝ) (cap cost : κ → ℝ) (use : ι → κ → ℝ)
    (hf : ∀ i ∈ rows, 0 ≤ flow i) (hc : ∀ j ∈ cols, 0 ≤ cost j)
    (hr : ∀ i ∈ rows, reward i ≤ ∑ j ∈ cols, use i j * cost j)
    (hb : ∀ j ∈ cols, ∑ i ∈ rows, flow i * use i j ≤ cap j) :
    ∑ i ∈ rows, flow i * reward i ≤ ∑ j ∈ cols, cap j * cost j := by
  calc
    _ ≤ ∑ i ∈ rows, flow i * ∑ j ∈ cols, use i j * cost j :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr i hi) (hf i hi)
    _ = ∑ j ∈ cols, (∑ i ∈ rows, flow i * use i j) * cost j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hb j hj) (hc j hj)

/-- A translated kernel with total mass one uses the same density budget
    even when different lattice centres cover the same continuous point. -/
theorem projection {κ : Type} (s : Finset κ) (k demand : κ → ℝ) (B : ℝ)
    (hk : ∀ j ∈ s, 0 ≤ k j) (hm : ∑ j ∈ s, k j = 1)
    (hd : ∀ j ∈ s, 0 < k j → demand j ≤ B) :
    ∑ j ∈ s, demand j * k j ≤ B := by
  calc
    _ ≤ ∑ j ∈ s, B * k j := by
      refine Finset.sum_le_sum fun j hj => ?_
      rcases (hk j hj).eq_or_lt with h|h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_right (hd j hj h) h.le
    _ = B := by rw [← Finset.mul_sum, hm, mul_one]

/-- A boundary union estimate can be subtracted without any independence. -/
theorem survivingMass {ι : Type} (s : Finset ι) (w r loss : ι → ℝ)
    (bad : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ w i * r i)
    (hl : ∀ i ∈ s, loss i ≤ bad i) :
    (∑ i ∈ s, w i * r i) - (∑ i ∈ s, w i * r i * bad i) ≤
    ∑ i ∈ s, w i * (1-loss i) * r i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_left (hl i hi) (h i hi)]

theorem leafTransfer (r a v z : ℝ)
    (hz : z = 2-2*a) (hr : a < r) :
    (r+v+a-2)*a/((r-a)*(2-a-v)) =
      (1+(v-z)/(r-a))*a/(2-a-v) := by
  have hpos : r-a ≠ 0 := by linarith
  rw [hz, div_mul_eq_div_div]
  congr 1
  field_simp
  ring

theorem sixLeafCap (b c v : ℝ) (h : 6*v ≤ b+3*c) :
    c+6*(10*c+45*v) ≤ 45*b+196*c := by linarith

end MarginalPacking

#print axioms MarginalPacking.weakDuality
#print axioms MarginalPacking.projection
#print axioms MarginalPacking.survivingMass
#print axioms MarginalPacking.leafTransfer
#print axioms MarginalPacking.sixLeafCap
