import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

def Aggregate (g p r s a b w : ℚ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ w ∧ r*g ≤ a+b ∧ r*(2*g-p) ≤ 2*a+b ∧ s*(2*g-p) ≤ b+3*w

theorem aggregate_dual {g p r s a b w : ℚ} (h : Aggregate g p r s a b w) :
    max (r*g) ((r*g + (r+s)*(2*g-p))/3) ≤ a+b+w := by
  obtain ⟨_,_,hw,h1,h2,h3⟩ := h
  exact max_le (by linarith) (by linarith)

theorem aggregate_primal {g p r s : ℚ} (hp : 0 ≤ p) (hg : p ≤ g) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ a b w, Aggregate g p r s a b w ∧
      a+b+w = max (r*g) ((r*g + (r+s)*(2*g-p))/3) := by
  have h1 := mul_nonneg hr hp
  have h2 := mul_le_mul_of_nonneg_left hg hr
  have h3 := mul_nonneg hs (show 0 ≤ 2*g-p by linarith)
  by_cases h : r*p ≤ s*(2*g-p)
  · refine ⟨r*(g-p),r*p,(s*(2*g-p)-r*p)/3,?_,?_⟩
    · unfold Aggregate; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
    · rw [max_eq_right (by linarith)]; ring
  · refine ⟨r*g-s*(2*g-p),s*(2*g-p),0,?_,?_⟩
    · unfold Aggregate; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
    · rw [max_eq_left (by linarith)]; ring

end VizingCartesianDominationSystems
