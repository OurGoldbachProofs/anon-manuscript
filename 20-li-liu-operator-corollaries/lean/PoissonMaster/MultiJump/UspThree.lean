import PoissonMaster.MultiJump.UspThreeMass
import PoissonMaster.MultiJump.GramBridge
import PoissonMaster.MultiJump.UspThreeColumn0
import PoissonMaster.MultiJump.UspThreeColumn1
import PoissonMaster.MultiJump.UspThreeColumn2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Events.uspThree
theorem certified : gramTest code 20354228165324 rows 3 = true := by
  exact two factor0 factor1 factor2 (by decide +kernel)
end PoissonMaster.MultiJump.Events.uspThree
