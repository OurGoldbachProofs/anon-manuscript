import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.WeightedProducts

variable {V : Type*}

/-- All logarithms include the normalized place weight. -/
def ProductFormula (v : Finset V) (u : V → ℝ) : Prop :=
  (∑ x ∈ v, u x) = 0

def LocalLoss (v : Finset V) (u error gain : V → ℝ) : Prop :=
  ∀ x ∈ v, u x ≤ error x - gain x

theorem balance {v : Finset V} {u e g : V → ℝ}
    (global : ProductFormula v u) (localBound : LocalLoss v u e g) :
    (∑ x ∈ v, g x) ≤ ∑ x ∈ v, e x := by
  have h := Finset.sum_le_sum localBound
  rw [Finset.sum_sub_distrib, global] at h
  exact sub_nonneg.mp h

theorem propagate_separation {v : Finset V} {δ h weight missed : V → ℝ}
    {T : ℝ} (global : ProductFormula v δ)
    (digits : ∀ x ∈ v, δ x ≤ (2*missed x + T * weight x) - h x) :
    (∑ x ∈ v, h x) ≤ 2*(∑ x ∈ v, missed x) + T*(∑ x ∈ v, weight x) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact balance global digits

theorem loss_on_large_fibres {v : Finset V} {u e h : V → ℝ}
    {κ : ℝ} (prod : ProductFormula v u) (bound : ∀ x ∈ v, u x ≤ e x - κ*h x) :
    κ * (∑ x ∈ v, h x) ≤ ∑ x ∈ v, e x := by
  rw [Finset.mul_sum]
  exact balance prod bound

theorem uniform_exclusion {v : Finset V} {δ h u weight missed e : V → ℝ}
    {T κ : ℝ} (hκ : 0 ≤ κ)
    (sep : ProductFormula v δ) (det : ProductFormula v u)
    (digits : ∀ x ∈ v, δ x ≤ (2*missed x + T*weight x) - h x)
    (cost : ∀ x ∈ v, u x ≤ e x - κ*missed x)
    (large : 2*T*(∑ x ∈ v, weight x) ≤ ∑ x ∈ v, h x)
    (small : 4*(∑ x ∈ v, e x) < κ*(∑ x ∈ v, h x)) : False := by
  have ha := propagate_separation sep digits
  have hb := loss_on_large_fibres det cost
  have hc : (∑ x ∈ v, h x) ≤ 4*(∑ x ∈ v, missed x) := by
    linarith only [ha, large]
  linarith only [hb, small, mul_le_mul_of_nonneg_left hc hκ]

theorem high_cost_impossible {n d H L W : ℝ} (hd : 2 ≤ d)
    (hn : 0 < n) (hH : 0 < H)
    (hl : 128*d^3 * L < n)
    (hw : 128*d^3 * W ≤ H) :
    4*(n*L*H + n^2*W) < n^2/(8*d^3)*H := by
  have hd' : 0 < d := by linarith
  have hm := mul_lt_mul_of_pos_right hl (mul_pos hn hH)
  have hk := mul_le_mul_of_nonneg_left hw (sq_nonneg n)
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  nlinarith only [hm, hk, mul_pos (sq_pos_of_pos hn) hH]

theorem floor_blocks {M n s : ℕ} (h : n = 2*M*s) :
    2*M*(M*s*(2*s-1)) = n^2 - M*n := by
  rw [h, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  ring_nf

end EffectiveUnlikelyIntersections.WeightedProducts

#print axioms EffectiveUnlikelyIntersections.WeightedProducts.balance
#print axioms EffectiveUnlikelyIntersections.WeightedProducts.propagate_separation
#print axioms EffectiveUnlikelyIntersections.WeightedProducts.loss_on_large_fibres
#print axioms EffectiveUnlikelyIntersections.WeightedProducts.uniform_exclusion
#print axioms EffectiveUnlikelyIntersections.WeightedProducts.high_cost_impossible
#print axioms EffectiveUnlikelyIntersections.WeightedProducts.floor_blocks
