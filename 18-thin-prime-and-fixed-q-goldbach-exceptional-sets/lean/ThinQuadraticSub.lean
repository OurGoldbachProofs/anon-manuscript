import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinQuadraticSub

theorem grouping (a b r : ℝ) (h : a+b+r=1) (hab : b ≤ a)
    (hr : r ≤ 631/10000) : 1-a < 3/4-6*(364/10000) := by linarith

theorem cramer_range (r p : ℝ) (hr : r ≤ 728/10000) (hp : p ≤ 2*(728/10000)) :
    3*p+6*r < 1 ∧ 2*p+4*r < 1 := by constructor <;> linarith

theorem height_budget (d e p r t : ℝ) (he : e=t-r-p/2) (hd : d ≤ p+2*e) :
    d ≤ 2*(t-r) := by linarith

theorem neighbour_sum (r z t : ℝ) (hz : z ≤ t) :
    7*(z-r)-z ≤ 7*(t-r)-t := by linarith

theorem sparse_layer (n r : ℝ) (hr : 631/10000 ≤ r)
    (hn : n ≤ 7*(728/10000-r)) : n+728/10000 < 4/28 := by linarith

theorem paired_fourth (a b : ℝ) (ha : a ≤ 3-728/10000) (hb : b ≤ 3-728/10000) :
    (a+b)/2-2 ≤ 9272/10000 := by linarith

theorem quarter_gap (s : ℝ) (h : 1/8 < s) :
    1/4 < 2*s ∧ 1-4*s < 1/2 ∧ 1-3*s < 3/4 := by
  exact ⟨by linarith, by linarith, by linarith⟩

end ThinQuadraticSub
#print axioms ThinQuadraticSub.grouping
#print axioms ThinQuadraticSub.cramer_range
#print axioms ThinQuadraticSub.height_budget
#print axioms ThinQuadraticSub.neighbour_sum
#print axioms ThinQuadraticSub.sparse_layer
#print axioms ThinQuadraticSub.paired_fourth
#print axioms ThinQuadraticSub.quarter_gap
