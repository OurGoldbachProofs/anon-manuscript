import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support121 : supportedAt sample .arrow .back .arrow := by decide +kernel

theorem symmetry121 : symmetricAt sample .arrow .back .arrow := by decide +kernel

theorem marginal121 : marginal sample .arrow .back .arrow = 0 := by decide +kernel

theorem degree121 : degreeAt sample 4280427 12500000 .arrow .back .arrow := by decide +kernel

end Chc.Lower
