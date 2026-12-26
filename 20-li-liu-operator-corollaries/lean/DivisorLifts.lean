import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DivisorLifts

open Finset

theorem localCenter {α : Type} [DecidableEq α] (s : Finset α) (a : α) (ha : a ∈ s) :
    ∑ m ∈ s, ((if m = a then (1:ℝ) else 0) - 1/(s.card:ℝ)) = 0 := by
  have hn : (s.card:ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left ha, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem independentCoordinate {α β : Type} (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) (hf : ∑ m ∈ s, f m = 0) :
    ∑ n ∈ t, ∑ m ∈ s, f m * g n = 0 := by
  simp_rw [← Finset.sum_mul, hf, zero_mul, Finset.sum_const_zero]

theorem productCenter {ι : Type} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) :
    (∏ i ∈ s, a i) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, (a i - b i)) * ∏ i ∈ s \ t, b i := by
  simpa only [sub_add_cancel] using
    (Finset.prod_add (s := s) (fun i => a i - b i) b)

theorem diagonalMass {ι : Type} (t : Finset ι) (c : ι → ℝ) (A B : ℝ)
    (h : ∑ i ∈ t, |c i| ≤ A) (f : ι → ℝ)
    (hb : 0 ≤ B) (hf : ∀ i ∈ t, f i ≤ B) :
    ∑ i ∈ t, |c i| * f i ≤ A*B := by
  refine le_trans (b := ∑ i ∈ t, |c i| * B) ?_ ?_
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg _)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right h hb

theorem normalizedPeriod (P M d : ℝ) (hp : 0 < P) (hm : 0 < M) (hd : 0 < d) :
    (M/(d*P))/(M/d) = 1/P ∧ (d*P/M)/P = d/M := by
  constructor <;> field_simp

theorem smallRange (r b : ℝ) (hl : 13/100000 ≤ r) (hu : r ≤ 31/100000)
    (hb : b ≤ 1/10000) :
    b + 1/100000 - r ≤ -2/100000 ∧
    2*(b+r)+2*r-(1/2-r)/2 ≤ -248/1000 := by
  constructor <;> linarith

theorem firstCrossing (s t : ℝ) (hs : s < 28/100000) (ht : t < 3/10000)
    (h : 28/100000 ≤ s+t) :
    13/100000 < (s+t)/2 ∧ (s+t)/2 < 31/100000 := by
  constructor <;> linarith

end DivisorLifts

#print axioms DivisorLifts.localCenter
#print axioms DivisorLifts.independentCoordinate
#print axioms DivisorLifts.productCenter
#print axioms DivisorLifts.diagonalMass
#print axioms DivisorLifts.normalizedPeriod
#print axioms DivisorLifts.smallRange
#print axioms DivisorLifts.firstCrossing
