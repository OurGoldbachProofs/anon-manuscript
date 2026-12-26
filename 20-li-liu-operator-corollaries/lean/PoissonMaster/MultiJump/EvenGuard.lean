import PoissonMaster.MultiJump.EvenBudget
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Even
open PoissonMaster.MultiJump.EvenKernel
open PoissonMaster.MultiJump.Integrals
def target : ℚ := 182/125
def diffScore (v : ℚ) : ℚ :=
  (1+1/(2*target))*(G+cut*v*gV)-
    (B+v*(cut^2*bV+cut*centreLink)-(allFee-v*removed)/2*(10000/10001)+costCap/2)-10*err
def deficit := min (diffScore (val rootFloor)) (diffScore (val (rootFloor+1)))
theorem fixed :
    0 < target ∧ target < x ∧ 2-1/target < h ∧ 0 < deficit ∧ saving < costCap ∧
    (17093056 : ℚ) ≤ costCap*10^12 ∧ costCap*10^12 < 17093057 ∧
    (305255618 : ℚ) ≤ deficit*10^12 ∧ deficit*10^12 < 305255619 := by decide +kernel
end PoissonMaster.MultiJump.Even
