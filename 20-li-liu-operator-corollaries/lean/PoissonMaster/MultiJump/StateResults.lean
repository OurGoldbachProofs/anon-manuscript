import PoissonMaster.MultiJump.StateSeparation
import PoissonMaster.MultiJump.Faces
import PoissonMaster.MultiJump.SoHalf
import PoissonMaster.MultiJump.UspHalf
import PoissonMaster.MultiJump.SoTwo
import PoissonMaster.MultiJump.UspTwo
import PoissonMaster.MultiJump.SoThree
import PoissonMaster.MultiJump.UspThree
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Events


theorem proportions :
    (2679672:ℕ) > 2670419 ∧
    (2588928:ℕ) > 2578641 ∧
    (12665229:ℕ) > 12663775 ∧
    (12662173:ℕ) > 12660454 ∧
    (16695172:ℕ) > 16694550 ∧
    (16694780:ℕ) > 16694021 := by decide +kernel

theorem digitBudget :
    indices.all (fun js =>
      decide (js.length ≤ 5 ∧
        ((List.range 8).map fun j => ([1,1,2,4,10,26]:List ℕ)[js.count j]!).prod ≤ 26)) = true ∧
    65*(65*2^47*5*(26*scale.natAbs))^2 < radix/4 := by decide +kernel

end PoissonMaster.MultiJump.Events
