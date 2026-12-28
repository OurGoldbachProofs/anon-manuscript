import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support211 : supportedAt sample .back .arrow .arrow := by decide +kernel

theorem symmetry211 : symmetricAt sample .back .arrow .arrow := by decide +kernel

theorem marginal211 : marginal sample .back .arrow .arrow = 221288097072054994 := by decide +kernel

theorem degree211 : degreeAt sample 4280427 12500000 .back .arrow .arrow := by decide +kernel

end Chc.Lower
