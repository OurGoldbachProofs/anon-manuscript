import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support102 : supportedAt sample .arrow .blank .back := by decide +kernel

theorem symmetry102 : symmetricAt sample .arrow .blank .back := by decide +kernel

theorem marginal102 : marginal sample .arrow .blank .back = 4261250610490024 := by decide +kernel

theorem degree102 : degreeAt sample 4280427 12500000 .arrow .blank .back := by decide +kernel

end Chc.Lower
