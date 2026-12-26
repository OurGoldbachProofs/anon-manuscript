import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace WeightedReversal

/-- Normalize the two independent extensions of each middle edge. -/
theorem normalize {ι : Type} (s : Finset ι) (l r : ι → ℝ)
    (hl : 0 < ∑ i ∈ s, l i) (hr : 0 < ∑ i ∈ s, r i) :
    (∑ i ∈ s, ∑ j ∈ s, (l i * r j) /
      ((∑ a ∈ s, l a) * (∑ b ∈ s, r b))) = 1 := by
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  exact div_self (mul_pos hl hr).ne'

theorem orientation {ι : Type} (s : Finset ι) (w : ι → ℝ) (a b : ι → ℕ)
    (flip : ι ≃ ι) (mem : ∀ i, i ∈ s ↔ flip i ∈ s)
    (weight : ∀ i, w (flip i) = w i) (rev : ∀ i, a (flip i) = b i)
    (rev' : ∀ i, b (flip i) = a i) (nn : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i) ≤ 2 * ∑ i ∈ s, if b i ≤ a i then w i else 0 := by
  let f (i : ι) := if b i ≤ a i then w i else 0
  have h : (∑ i ∈ s, f (flip i)) = ∑ i ∈ s, f i :=
    Finset.sum_equiv flip mem fun _ _ => rfl
  change (∑ i ∈ s, w i) ≤ 2 * ∑ i ∈ s, f i
  rw [two_mul]
  calc
    _ ≤ ∑ i ∈ s, (f i + f (flip i)) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [f, rev, rev', weight]
      have hp := nn i hi
      split_ifs <;> linarith
    _ = _ := by rw [Finset.sum_add_distrib, h]

theorem pay_one_degree {ι : Type} (s : Finset ι) (d : ℝ)
    (c : ι → ℝ) (h : ∀ i ∈ s, d ≤ c i) (hd : 0 < d) (hs : 0 < s.card) :
    (∑ i ∈ s, 1 / ((s.card : ℝ) * c i)) ≤ 1 / d := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast hs
  calc
    _ ≤ ∑ _i ∈ s, 1 / ((s.card : ℝ) * d) := by
      apply Finset.sum_le_sum
      exact fun i hi => one_div_le_one_div_of_le (mul_pos hp hd)
        (mul_le_mul_of_nonneg_left (h i hi) hp.le)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

theorem merge_cost {z r v w n R : ℝ} (h : w+n ≤ 2*(z-r))
    (hz : z ≤ 2*v)
    (hR : R ≤ 2*v-z+n+w ∨ R ≤ 2*(2*v-z)+n+w) :
    R ≤ 2*(2*v-r) := by rcases hR with h₁|h₂ <;> linarith

theorem fourth_bound {v r R : ℝ} (hv : v ≤ 1/26) (hr : 1/2-12*v ≤ r)
    (hR : R ≤ 2*(2*v-r)) : 3-4*v+R ≤ 3-1/13 := by linarith

theorem main_budget {s : ℝ} (hs : s < 1/26) :
    7/8+17/200 < 1-s ∧ 3/4 + 17/100 + s < 1-s ∧
    4*s < 17/100 ∧ 24*s < 1 ∧ 11*(28*s-1) < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end WeightedReversal

#print axioms WeightedReversal.normalize
#print axioms WeightedReversal.orientation
#print axioms WeightedReversal.pay_one_degree
#print axioms WeightedReversal.merge_cost
#print axioms WeightedReversal.fourth_bound
#print axioms WeightedReversal.main_budget
