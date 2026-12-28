import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support201 : supportedAt sample .back .blank .arrow := by decide +kernel

theorem symmetry201 : symmetricAt sample .back .blank .arrow := by decide +kernel

theorem marginal201 : marginal sample .back .blank .arrow = 3742007841533388 := by decide +kernel

theorem degree201 : degreeAt sample 4280427 12500000 .back .blank .arrow := by decide +kernel

end Chc.Lower
