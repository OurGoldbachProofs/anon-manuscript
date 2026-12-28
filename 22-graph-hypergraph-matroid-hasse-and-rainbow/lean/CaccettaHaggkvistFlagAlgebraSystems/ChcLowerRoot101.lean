import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support101 : supportedAt sample .arrow .blank .arrow := by decide +kernel

theorem symmetry101 : symmetricAt sample .arrow .blank .arrow := by decide +kernel

theorem marginal101 : marginal sample .arrow .blank .arrow = 224906623275435578 := by decide +kernel

theorem degree101 : degreeAt sample 4280427 12500000 .arrow .blank .arrow := by decide +kernel

end Chc.Lower
