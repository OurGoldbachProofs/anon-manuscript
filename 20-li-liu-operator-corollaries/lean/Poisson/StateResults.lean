import Poisson.StateFace1
import Poisson.StateFace2
import Poisson.StateFace3
import Poisson.StateNewRow
import Poisson.StateProducts
import Poisson.SoHalf
import Poisson.UspHalf
import Poisson.SoTwo
import Poisson.UspTwo
import Poisson.SoThree
import Poisson.UspThree
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
namespace Poisson.Events


theorem proportions :
    (2700131:ℕ) > 2679672 ∧
    (2607750:ℕ) > 2588928 ∧
    (12670646:ℕ) > 12665229 ∧
    (12666587:ℕ) > 12662173 ∧
    (16699278:ℕ) > 16695172 ∧
    (16698380:ℕ) > 16694780 := by decide +kernel
#print axioms proportions

theorem digitBudget :
    indices.all (fun js =>
      decide (js.length ≤ 4 ∧
        ((List.range 12).map fun j => ([1,1,2,4,10]:List ℕ)[js.count j]!).prod ≤ 10)) = true ∧
    148*(148*2^47*12*(10*scale.natAbs))^2 < radix/4 ∧ digits.length = 99 * 36 ∧
    flags.length = 208 ∧ indices.length = 4 * 37 := by decide +kernel
#print axioms digitBudget

end Poisson.Events
