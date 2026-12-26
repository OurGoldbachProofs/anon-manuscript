import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClusterBudget

theorem major_cost {s v r z p : ℝ} (hs : s ≤ 17/440) (hv : v ≤ s)
    (hz : z ≤ 2*v) (hw : r+p/2 ≤ z) :
    -1/4 + 2*r+p < -z ∧ 6*z+6*r+3*p < 1 := by
  constructor <;> linarith

theorem independence {s v r z a : ℝ} (hs : s ≤ 17/440)
    (hv : v ≤ s) (hr : 1/2-12*v ≤ r) (hz : z ≤ 2*v) (ha : a=z-r) :
    4*a < 1/4-2*s ∧ 11*a < 1 := by
  constructor <;> linarith

theorem interpolate {n l f c y : ℝ} (h : n ≤ y+f) (k : n ≤ y+l+c-f) :
    n ≤ y+(l+c)/2 := by linarith

theorem moment {s v r z l c n : ℝ}
    (hs : s ≤ 17/440) (hv : v ≤ s) (hr : 1/2-12*v ≤ r)
    (hl : l ≤ z-r)
    (hc : c ≤ 0 ∨ c ≤ 2*v-(1/6-r/3-l)/2 ∨ c ≤ 2*v-(1/4-2*s-2*l)/2)
    (hstar : n ≤ 2*v-z+(z-r)+2*l)
    (hwalk : n ≤ 2*(2*v-z)+(z-r)+(l+c)/2) :
    n - 4*v ≤ -2*s := by
  rcases hc with h | h | h <;> linarith

theorem budget {s : ℝ} (hs : s < 17/440) :
    4*s < 1/4-2*s ∧ 24*s < 1 ∧ 1/3 < 1/2-4*s ∧
      1/2-12*s > 0 ∧ 7/8 + (1/4-2*s)/2 = 1-s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem endpoint :
    1 - 2*(17/440 : ℝ) = 203/220 ∧ (203/220 : ℝ) < 12/13 := by
  norm_num

end ClusterBudget

#print axioms ClusterBudget.major_cost
#print axioms ClusterBudget.independence
#print axioms ClusterBudget.interpolate
#print axioms ClusterBudget.moment
#print axioms ClusterBudget.budget
#print axioms ClusterBudget.endpoint
