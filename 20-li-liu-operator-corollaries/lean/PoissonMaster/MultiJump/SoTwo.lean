import PoissonMaster.MultiJump.SoTwoMass
import PoissonMaster.MultiJump.GramBridge
import PoissonMaster.MultiJump.SoTwoColumn0
import PoissonMaster.MultiJump.SoTwoColumn1
import PoissonMaster.MultiJump.SoTwoColumn2
import PoissonMaster.MultiJump.SoTwoColumn3
import PoissonMaster.MultiJump.SoTwoColumn4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Events.soTwo
theorem certified : gramTest code 21171228020031 rows 12 = true := by
  exact four factor0 factor1 factor2 factor3 factor4 (by decide +kernel)
end PoissonMaster.MultiJump.Events.soTwo
