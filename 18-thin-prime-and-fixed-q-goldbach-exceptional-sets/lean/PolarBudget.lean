import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PolarBudget

theorem small_slots {v a b : ℝ} (hv : v ≤ 1/24)
    (ha : a < 2*v) (hb : b < 2*v) : a+b < 1/2-4*v := by linarith

theorem long_slot {v r t u R : ℝ} (hv : v ≤ 1/24) (hr : r ≤ 2*v)
    (hs : r+t+u = 1) (h : t ≤ u) (hR : R = 1-u) :
    2*R ≤ 3/2-10*v ∧ 2*R/3-1/2 ≤ -2*v := by
  constructor <;> linarith

theorem packed {v R h q : ℝ} (hv : v ≤ 1/24) (hv' : 0 ≤ v)
    (hR : 2*R ≤ 3/2-10*v) (hh : h = 1/2-2*v)
    (hq : 4*v ≤ q) (hq' : q ≤ 1-4*v) :
    2*R-3*h ≤ -4*v ∧ -h ≤ -4*v ∧ -q ≤ -4*v ∧
    -2*h ≤ -4*v ∧ q-4*v-2*h ≤ -4*v ∧ 2*R/3-1/2 ≤ -2*v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem budget {v k : ℝ} (hv : v ≤ 1/24) (hk : k = 4*v) :
    7/8+k/2 ≤ 1-v ∧ 3/4+k+v ≤ 1-v ∧
    v+k < 1/4 ∧ 1/3 ≤ 1/2-4*v := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem paired_bound {v k : ℝ} (h : 4*v ≤ k) (h' : 7/8+k/2 ≤ 1-v) :
    v ≤ 1/24 := by linarith

theorem sharp {v r : ℝ} (hr : r=2*v)
    (h : 1+r-3*(1/2-2*v) ≤ -4*v) : v ≤ 1/24 := by linarith

theorem endpoint :
    1-2*(1/24:ℝ) = 11/12 ∧ (11/12:ℝ) < 23/25 ∧
    (203/220:ℝ)-11/12 = 1/165 := by norm_num

end PolarBudget

#print axioms PolarBudget.small_slots
#print axioms PolarBudget.long_slot
#print axioms PolarBudget.packed
#print axioms PolarBudget.budget
#print axioms PolarBudget.paired_bound
#print axioms PolarBudget.sharp
#print axioms PolarBudget.endpoint
