import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support111 : supportedAt sample .arrow .arrow .arrow := by decide +kernel

theorem symmetry111 : symmetricAt sample .arrow .arrow .arrow := by decide +kernel

theorem marginal111 : marginal sample .arrow .arrow .arrow = 221288097072054994 := by decide +kernel

theorem degree111 : degreeAt sample 4280427 12500000 .arrow .arrow .arrow := by decide +kernel

end Chc.Lower
