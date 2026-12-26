import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LayerRanks

theorem retained_rank {I d x u p k : ℝ} (xlim : x ≤ 1-2*I+2*d) (ulim : u ≤ 2*d)
    (size : 2*p-1-x ≤ k) (plane : 3*x+u < 1)
    (h : k ≤ 3*p-2 ∨ 2*(x+u) ≥ p+k ∨ x+u ≥ p-x ∨ 3*x+u ≥ 1) :
    2*(I-d) ≤ p ∨ 3*p ≤ 1+3*(1-2*I+2*d)+4*d ∨ p ≤ 2*(1-2*I+2*d)+2*d := by
  rcases h with h|h|h|h
  · left; linarith
  · right; left; linarith
  · right; right; linarith
  · linarith

theorem narrow_layer {x u r k : ℝ}
    (hi : x ≤ 1/100) (a : 306/1000 ≤ r) (b : r ≤ 49/100)
    (size : 4*r-1-x ≤ k)
    (h : k ≤ 6*r-2 ∨ 2*(x+u) ≥ 2*r+k ∨ x+u ≥ 2*r-x ∨ 3*x+u ≥ 1) :
    41/100 ≤ x+u := by rcases h with h|h|h|h <;> linarith

theorem cubic_layer {x u r k : ℝ}
    (u0 : 0 ≤ u) (a : 39/127 ≤ r) (b : r ≤ 44/127) (hk : 0 ≤ k)
    (size : 4*r-1-x ≤ k)
    (h : k ≤ 6*r-2 ∨ 2*(x+u) ≥ 2*r+k ∨ x+u ≥ 2*r-x ∨ 3*x+u ≥ 1) :
    39/127 ≤ x+u := by rcases h with h|h|h|h <;> linarith

theorem quartic_layer {x u r k : ℝ} (hi : x < 24/100) (a : 33/100 ≤ r)
    (b : r ≤ 38/100) (size : 4*r-1-x ≤ k)
    (h : k ≤ 6*r-2 ∨ 2*(x+u) ≥ 2*r+k ∨ x+u ≥ 2*r-x ∨ 3*x+u ≥ 1) :
    33/100 ≤ x+u := by rcases h with h|h|h|h <;> linarith

theorem piecewise_cost {a : ℝ} (ha : 33/100 < a) :
    max (5/8 : ℝ) (max (3/4-24/200) ((5-a)/4-17/32)) < 509/800 := by
  rw [max_lt_iff, max_lt_iff]
  constructor
  · norm_num
  constructor <;> linarith

end LayerRanks

#print axioms LayerRanks.retained_rank
#print axioms LayerRanks.narrow_layer
#print axioms LayerRanks.cubic_layer
#print axioms LayerRanks.quartic_layer
#print axioms LayerRanks.piecewise_cost
