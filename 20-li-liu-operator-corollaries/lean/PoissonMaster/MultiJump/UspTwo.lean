import PoissonMaster.MultiJump.UspTwoMass
import PoissonMaster.MultiJump.GramBridge
import PoissonMaster.MultiJump.UspTwoColumn0
import PoissonMaster.MultiJump.UspTwoColumn1
import PoissonMaster.MultiJump.UspTwoColumn2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Events.uspTwo
theorem certified : gramTest code 21127734226164 rows 5 = true := by
  exact two factor0 factor1 factor2 (by decide +kernel)
end PoissonMaster.MultiJump.Events.uspTwo
