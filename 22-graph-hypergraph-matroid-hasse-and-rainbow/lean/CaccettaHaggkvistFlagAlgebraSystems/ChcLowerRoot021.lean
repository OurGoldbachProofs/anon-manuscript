import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support021 : supportedAt sample .blank .back .arrow := by decide +kernel

theorem symmetry021 : symmetricAt sample .blank .back .arrow := by decide +kernel

theorem marginal021 : marginal sample .blank .back .arrow = 224906623275435578 := by decide +kernel

theorem degree021 : degreeAt sample 4280427 12500000 .blank .back .arrow := by decide +kernel

end Chc.Lower
