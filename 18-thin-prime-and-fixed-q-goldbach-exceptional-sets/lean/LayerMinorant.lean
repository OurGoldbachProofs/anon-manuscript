import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LayerMinorant

noncomputable def credit (s : ℝ) : ℝ :=
  if s < 4138/10000 then min 1 (2/5+16*(2/5-s))
  else if 1/2 < s ∧ s < 5862/10000 then 1 else 0

noncomputable def debit (s : ℝ) : ℝ :=
  if s ≤ 5862/10000 then
    max (if s < 1/2 then 1 else 0) (credit (1-s) - (2/5+16*(2/5-(1-s))))
  else 0

theorem credit_le (u : ℝ) : credit u ≤ 1 := by
  unfold credit
  split
  · exact min_le_left _ _
  · split <;> norm_num

theorem debit_nonneg (u : ℝ) : 0 ≤ debit u := by
  unfold debit
  split
  · apply le_trans _ (le_max_left _ _)
    split <;> norm_num
  · exact le_rfl

theorem debit_large (u : ℝ) (hu : u < 1/2) : 1 ≤ debit u := by
  unfold debit
  rw [ite_eq_left (by linarith : u ≤ 5862/10000), ite_eq_left hu]
  exact le_max_left _ _

theorem pair_complement (u : ℝ) : credit u + credit (1-u) ≤ 1 := by
  have h := credit_le u
  have k := credit_le (1-u)
  by_cases a : u < 4138/10000
  · have hz : credit (1-u) = 0 := by
      unfold credit
      split_ifs <;> first | rfl | linarith
    linarith
  by_cases b : 1/2 < u ∧ u < 5862/10000
  · have hz : credit (1-u) = 0 := by
      unfold credit
      rcases b with ⟨b,c⟩
      split_ifs <;> first | rfl | linarith
    linarith
  have hz : credit u = 0 := by unfold credit; rw [ite_eq_right a, ite_eq_right b]
  linarith

theorem five_affine (u : ℝ) :
    credit u - debit (1-u) ≤ 2/5+16*(2/5-u) := by
  by_cases h : 1-u ≤ 5862/10000
  · unfold debit
    rw [ite_eq_left h, sub_sub_cancel]
    linarith [le_max_right (if 1-u < 1/2 then (1:ℝ) else 0) (credit u - (2/5+16*(2/5-u)))]
  · have p : credit u ≤ 2/5+16*(2/5-u) := by
      unfold credit
      rw [ite_eq_left (by linarith : u < 4138/10000)]
      exact min_le_right _ _
    linarith [debit_nonneg (1-u)]

theorem five_bound {ι : Type} (s : Finset ι) (x : ι → ℝ) (hc : s.card = 10)
    (hm : ∑ i ∈ s, x i = 4) :
    1 - (5:ℝ) + ∑ i ∈ s, (credit (x i) - debit (1-x i)) ≤ 0 := by
  have h := Finset.sum_le_sum (s := s) fun i _ => five_affine (x i)
  conv_rhs at h => rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hm]
  simp only [Finset.sum_const, hc, nsmul_eq_mul] at h
  norm_num at h
  rw [Finset.sum_sub_distrib]
  linarith

theorem six_bound {ι : Type} (s : Finset ι) (x : ι → ℝ) (hc : s.card = 15)
    (cost : ℝ) (h : 10 ≤ cost) :
    1 - (6:ℝ) + ∑ i ∈ s, credit (x i) - cost ≤ 0 := by
  have ht := Finset.sum_le_sum (s := s) fun i _ => credit_le (x i)
  rw [Finset.sum_const, hc, nsmul_eq_mul] at ht
  norm_num at ht
  linarith

theorem flat_pressure (a : ℝ) (ha : 17357/100000 < a) :
    2*(5862/10000+4/10000)-a < 1 := by linarith

theorem variable_cost (r a b : ℝ) (h : b < r) (k : r < a) :
    2+r-a < 2 ∧ 2-r+b < 2 := by constructor <;> linarith

end LayerMinorant
#print axioms LayerMinorant.credit_le
#print axioms LayerMinorant.debit_nonneg
#print axioms LayerMinorant.debit_large
#print axioms LayerMinorant.pair_complement
#print axioms LayerMinorant.five_affine
#print axioms LayerMinorant.five_bound
#print axioms LayerMinorant.six_bound
#print axioms LayerMinorant.flat_pressure
#print axioms LayerMinorant.variable_cost
