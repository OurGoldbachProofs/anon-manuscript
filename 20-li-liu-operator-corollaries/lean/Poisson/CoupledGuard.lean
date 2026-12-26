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
    (2493283 : ℚ) ≤ costCap*10^12 ∧ costCap*10^12 < 2493284 ∧
    (5754032148 : ℚ) ≤ deficit*10^12 ∧ deficit*10^12 < 5754032149 := by decide +kernel
def envelope0 := upperBound cut 187799062322692840467
def envelope1 := upperBound cut 23960423849067093533
def envelope2 := upperBound cut 6328002756935368123
def envelope3 := upperBound cut 210066181662163172269
def envelope4 := upperBound cut 73401441876199144665
def radiusSq := second^2/4
def scale : ℚ := (8/5)*17768819714833542/10^22
def degree : ℚ := 159
def singleBound := envelope0+err+degree*scale/2
def quadratic := scale*degree^2
def doubleBound := envelope1+radiusSq*envelope2+radiusSq^2*envelope3+radiusSq^3*envelope4+err
def traceWeight := (alpha+4/25)*densityMax
def traceOne := (alpha+4/25)*jointMax/2
def unrestricted := EvenUpper.single cut first singleBound quadratic traceOne +
  EvenUpper.double second doubleBound traceWeight
def rigid : ℚ := 33773/25000
def hardScore (v : ℚ) : ℚ :=
  (1+1/(2*rigid))*(G+cut*v*gV)-
    (B+v*(cut^2*bV+cut*centreLink)-(allFee-v*removed)/2*(10000000/10000001)+unrestricted/2)-10*err
def hardDeficit := min (hardScore (realBox rootFloor)) (hardScore (realBox (rootFloor+1)))
theorem arbitraryDegrees :
    c*(d.map (fun x => |x|)).sum < 1 ∧
    0 < target ∧ target < rigid ∧ rigid < x ∧ 2-1/rigid < h ∧ 0 < hardDeficit ∧
    (31049232982 : ℚ) ≤ singleBound*10^12 ∧ singleBound*10^12 < 31049232983 ∧
    (4609058728 : ℚ) ≤ doubleBound*10^12 ∧ doubleBound*10^12 < 4609058729 ∧
    (13367224 : ℚ) ≤ unrestricted*10^12 ∧ unrestricted*10^12 < 13367225 ∧
    (5671308 : ℚ) ≤ hardDeficit*10^12 ∧ hardDeficit*10^12 < 5671309 := by decide +kernel
#print axioms fixed
#print axioms arbitraryDegrees
end Poisson.Coupled
