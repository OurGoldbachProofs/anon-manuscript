import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support001 : supportedAt sample .blank .blank .arrow := by decide +kernel

theorem symmetry001 : symmetricAt sample .blank .blank .arrow := by decide +kernel

theorem marginal001 : marginal sample .blank .blank .arrow = 181211015773558702 := by decide +kernel

theorem degree001 : degreeAt sample 4280427 12500000 .blank .blank .arrow := by decide +kernel

end Chc.Lower
