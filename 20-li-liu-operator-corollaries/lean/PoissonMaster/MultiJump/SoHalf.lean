import PoissonMaster.MultiJump.SoHalfMass
import PoissonMaster.MultiJump.GramBridge
import PoissonMaster.MultiJump.SoHalfColumn0
import PoissonMaster.MultiJump.SoHalfColumn1
import PoissonMaster.MultiJump.SoHalfColumn2
import PoissonMaster.MultiJump.SoHalfColumn3
import PoissonMaster.MultiJump.SoHalfColumn4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Events.soHalf
theorem certified : gramTest code 36782045167127 rows 38 = true := by
  exact four factor0 factor1 factor2 factor3 factor4 (by decide +kernel)
end PoissonMaster.MultiJump.Events.soHalf
