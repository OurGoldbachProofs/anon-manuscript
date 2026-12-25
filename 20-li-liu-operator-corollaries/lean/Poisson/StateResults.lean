import Poisson.Faces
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
    (2670419:ℕ) > 2615000 ∧
    (2578641:ℕ) > 2515350 ∧
    (12663775:ℕ) > 12645620 ∧
    (12660454:ℕ) > 12641380 ∧
    (16694550:ℕ) > 16683950 ∧
    (16694021:ℕ) > 16683200 := by decide +kernel
#print axioms proportions

theorem digitBudget :
    indices.all (fun js =>
      decide (js.length ≤ 4 ∧
        ((List.range 7).map fun j => ([1,1,2,4,10]:List ℕ)[js.count j]!).prod ≤ 10)) = true ∧
    46*(46*2^47*5*(10*scale.natAbs))^2 < radix/4 := by decide +kernel
#print axioms digitBudget

end Poisson.Events
