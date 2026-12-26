import Poisson.CoupledBudget
import Poisson.EvenUpper
import Poisson.CoupledUpper0
import Poisson.CoupledUpper1
import Poisson.CoupledUpper2
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
noncomputable section
namespace Poisson.Coupled
open Poisson.EvenKernel
open Poisson.EvenGram Poisson.EvenUpper
def target : ℚ := 67/50
def diffScore (v : ℚ) : ℚ :=
  (1+1/(2*target))*(G+cut*v*gV)-
    (B+v*(cut^2*bV+cut*centreLink)-(allFee-v*removed)/2*(10000000/10000001)+costCap/2)-10*err
def deficit := min (diffScore (realBox rootFloor)) (diffScore (realBox (rootFloor+1)))
theorem fixed :
    0 < target ∧ target < x ∧ 2-1/target < h ∧ 0 < deficit ∧ saving < costCap ∧
    (1482988 : ℚ) ≤ costCap*10^12 ∧ costCap*10^12 < 1482989 ∧
    (5754470605 : ℚ) ≤ deficit*10^12 ∧ deficit*10^12 < 5754470606 := by decide +kernel
def envelope0 := upperBound cut 311526866775063942268
def envelope1 := upperBound cut 185642704164102812534
def envelope2 := upperBound cut 59361427424417645989
def envelope3 := upperBound cut 1430785715043766142192
def envelope4 := upperBound cut 12901338826656959281800
def radiusSq := (1/3-cut)^2/4
def singleBound := envelope0+err
def doubleBound := envelope1+radiusSq*envelope2+radiusSq^2*envelope3+radiusSq^3*envelope4+err
def traceWeight := (2/5:ℚ)*densityMax
def unrestricted := EvenUpper.single cut singleBound traceWeight +
  EvenUpper.double cut doubleBound traceWeight
def rigid : ℚ := 13509/10000
def hardScore (v : ℚ) : ℚ :=
  (1+1/(2*rigid))*(G+cut*v*gV)-
    (B+v*(cut^2*bV+cut*centreLink)-(allFee-v*removed)/2*(10000000/10000001)+unrestricted/2)-10*err
def hardDeficit := min (hardScore (realBox rootFloor)) (hardScore (realBox (rootFloor+1)))
theorem arbitraryDegrees :
    c*(d.map (fun x => |x|)).sum < 1 ∧
    0 < target ∧ target < rigid ∧ rigid < x ∧ 2-1/rigid < h ∧ 0 < hardDeficit ∧
    (49892857388 : ℚ) ≤ singleBound*10^12 ∧ singleBound*10^12 < 49892857389 ∧
    (29764728523 : ℚ) ≤ doubleBound*10^12 ∧ doubleBound*10^12 < 29764728524 ∧
    (25385925 : ℚ) ≤ unrestricted*10^12 ∧ unrestricted*10^12 < 25385926 ∧
    (9804623 : ℚ) ≤ hardDeficit*10^12 ∧ hardDeficit*10^12 < 9804624 := by decide +kernel
#print axioms fixed
#print axioms arbitraryDegrees
end Poisson.Coupled
