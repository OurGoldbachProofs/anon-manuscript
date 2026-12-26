import PoissonMaster.MultiJump.SoThreeMass
import PoissonMaster.MultiJump.GramBridge
import PoissonMaster.MultiJump.SoThreeColumn0
import PoissonMaster.MultiJump.SoThreeColumn1
import PoissonMaster.MultiJump.SoThreeColumn2
import PoissonMaster.MultiJump.SoThreeColumn3
import PoissonMaster.MultiJump.SoThreeColumn4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Events.soThree
theorem certified : gramTest code 20360420444460 rows 8 = true := by
  exact four factor0 factor1 factor2 factor3 factor4 (by decide +kernel)
end PoissonMaster.MultiJump.Events.soThree
