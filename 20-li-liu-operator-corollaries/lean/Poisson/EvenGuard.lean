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
    (990710 : ℚ) ≤ costCap*10^12 ∧ costCap*10^12 < 990711 ∧
    (316459660 : ℚ) ≤ deficit*10^12 ∧ deficit*10^12 < 316459661 := by decide +kernel
def envelope0 := upperBound cut 208671743726869517121
def envelope1 := upperBound cut 47579278490861241270
def envelope2 := upperBound cut 154989872790713193305
def envelope3 := upperBound cut 1377730741578930570302
def envelope4 := upperBound cut 13082520852410517454279
def radiusSq := (1/3-cut)^2/4
def singleBound := envelope0+err
def doubleBound := envelope1+radiusSq*envelope2+radiusSq^2*envelope3+radiusSq^3*envelope4+err
def traceWeight := (2/5:ℚ)*densityMax
def unrestricted := EvenUpper.single cut singleBound traceWeight +
  EvenUpper.double cut doubleBound traceWeight
def rigid : ℚ := 1457/1000
def hardScore (v : ℚ) : ℚ :=
  (1+1/(2*rigid))*(G+cut*v*gV)-
    (B+v*(cut^2*bV+cut*centreLink)-(allFee-v*removed)/2*(10000000/10000001)+unrestricted/2)-10*err
def hardDeficit := min (hardScore (realBox rootFloor)) (hardScore (realBox (rootFloor+1)))
theorem arbitraryDegrees :
    c*(d.map (fun x => |x|)).sum < 1 ∧
    0 < target ∧ target < rigid ∧ rigid < x ∧ 2-1/rigid < h ∧ 0 < hardDeficit ∧
    (33387620493 : ℚ) ≤ singleBound*10^12 ∧ singleBound*10^12 < 33387620494 ∧
    (7615222850 : ℚ) ≤ doubleBound*10^12 ∧ doubleBound*10^12 < 7615222851 ∧
    (20306071 : ℚ) ≤ unrestricted*10^12 ∧ unrestricted*10^12 < 20306072 ∧
    (3769372 : ℚ) ≤ hardDeficit*10^12 ∧ hardDeficit*10^12 < 3769373 := by decide +kernel
#print axioms fixed
#print axioms arbitraryDegrees
end Poisson.Even
