import PoissonMaster.MultiJump.UspHalfMass
import PoissonMaster.MultiJump.GramBridge
import PoissonMaster.MultiJump.UspHalfColumn0
import PoissonMaster.MultiJump.UspHalfColumn1
import PoissonMaster.MultiJump.UspHalfColumn2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Events.uspHalf
theorem certified : gramTest code 36053056889762 rows 14 = true := by
  exact two factor0 factor1 factor2 (by decide +kernel)
end PoissonMaster.MultiJump.Events.uspHalf
