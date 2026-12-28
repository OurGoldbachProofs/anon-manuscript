import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support221 : supportedAt sample .back .back .arrow := by decide +kernel

theorem symmetry221 : symmetricAt sample .back .back .arrow := by decide +kernel

theorem marginal221 : marginal sample .back .back .arrow = 221288097072054994 := by decide +kernel

theorem degree221 : degreeAt sample 4280427 12500000 .back .back .arrow := by decide +kernel

end Chc.Lower
