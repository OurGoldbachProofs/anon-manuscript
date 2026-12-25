import Poisson.Block0
import Poisson.Block1
import Poisson.Block2
import Poisson.Block3
import Poisson.Block4
import Poisson.Block5
import Poisson.Block6
import Poisson.MixedWeights
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace Poisson.Mixed
def combined := contracted0 ++ contracted1 ++ contracted2 ++ contracted3 ++ contracted4 ++ contracted5 ++ contracted6
theorem full : amps.length = 45 ∧ vec0.length = 45 ∧ combined.length = 45 ∧
    (dot amps vec0 : ℚ)/(10^8*denominator0) = linear.1 ∧
    (dot amps combined : ℚ)/(10^16*denominator0) = expense.1 ∧
    linear.2 = 0 ∧ expense.2 = 0 := by decide +kernel
#print axioms full
end Poisson.Mixed
