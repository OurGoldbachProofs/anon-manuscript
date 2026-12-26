import Poisson.EvenBudget
import Poisson.EvenUpper
import Poisson.EvenUpper0
import Poisson.EvenUpper1
import Poisson.EvenUpper2
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
noncomputable section
namespace Poisson.Even
open Poisson.EvenKernel
open Poisson.EvenGram Poisson.EvenUpper
def target : ℚ := 182/125
def diffScore (v : ℚ) : ℚ :=
  (1+1/(2*target))*(G+cut*v*gV)-
    (B+v*(cut^2*bV+cut*centreLink)-(allFee-v*removed)/2*(10000000/10000001)+costCap/2)-10*err
def deficit := min (diffScore (realBox rootFloor)) (diffScore (realBox (rootFloor+1)))
theorem fixed :
    0 < target ∧ target < x ∧ 2-1/target < h ∧ 0 < deficit ∧ saving < costCap ∧
    (1187204 : ℚ) ≤ costCap*10^12 ∧ costCap*10^12 < 1187205 ∧
    (316390819 : ℚ) ≤ deficit*10^12 ∧ deficit*10^12 < 316390820 := by decide +kernel
def envelope0 := upperBound cut 125071583199704912513
def envelope1 := upperBound cut 24121508241111015781
def envelope2 := upperBound cut 26197996437357811708
def envelope3 := upperBound cut 920911771007211917492
def envelope4 := upperBound cut 4776598469922294124211
def radiusSq := second^2/4
def scale : ℚ := (8/5)*11219659433397680/10^22
def degree : ℚ := 161
def singleBound := envelope0+err+degree*scale/2
def quadratic := scale*degree^2
def doubleBound := envelope1+radiusSq*envelope2+radiusSq^2*envelope3+radiusSq^3*envelope4+err
def traceWeight := (alpha+4/25)*densityMax
def traceOne := (alpha+4/25)*jointMax/2
def unrestricted := EvenUpper.single cut first singleBound quadratic traceOne +
  EvenUpper.double second doubleBound traceWeight
def rigid : ℚ := 145703/100000
def hardScore (v : ℚ) : ℚ :=
  (1+1/(2*rigid))*(G+cut*v*gV)-
    (B+v*(cut^2*bV+cut*centreLink)-(allFee-v*removed)/2*(10000000/10000001)+unrestricted/2)-10*err
def hardDeficit := min (hardScore (realBox rootFloor)) (hardScore (realBox (rootFloor+1)))
theorem arbitraryDegrees :
    c*(d.map (fun x => |x|)).sum < 1 ∧
    0 < target ∧ target < rigid ∧ rigid < x ∧ 2-1/rigid < h ∧ 0 < hardDeficit ∧
    (20156604085 : ℚ) ≤ singleBound*10^12 ∧ singleBound*10^12 < 20156604086 ∧
    (3860146882 : ℚ) ≤ doubleBound*10^12 ∧ doubleBound*10^12 < 3860146883 ∧
    (7261222 : ℚ) ≤ unrestricted*10^12 ∧ unrestricted*10^12 < 7261223 ∧
    (1253060 : ℚ) ≤ hardDeficit*10^12 ∧ hardDeficit*10^12 < 1253061 := by decide +kernel
#print axioms fixed
#print axioms arbitraryDegrees
end Poisson.Even
