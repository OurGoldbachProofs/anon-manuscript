import Mathlib
import HigherGenusFrobenius.JointTailBound
import HigherGenusFrobenius.FlagMass
import HigherGenusFrobenius.InductionCosts
import HigherGenusFrobenius.WeylBoxes
import HigherGenusFrobenius.QuadratureBounds
import HigherGenusFrobenius.ExclusionFibres
import HigherGenusFrobenius.ComponentBudgets
import HigherGenusFrobenius.SplitInduction
import HigherGenusFrobenius.PrimeEstimates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherGenusFrobenius

theorem joint_savings (g : ℚ) (h : 1 ≤ g) :
    InductionCosts.saving (2*g^2) g = 1/(4*g+2) ∧
    InductionCosts.saving (2*g^2+g-1/2) 1 = 1/(4*g^2+2*g+1) := by
  refine ⟨(InductionCosts.trace_balance g h).2.2.2, ?_⟩
  unfold InductionCosts.saving
  ring

end HigherGenusFrobenius
