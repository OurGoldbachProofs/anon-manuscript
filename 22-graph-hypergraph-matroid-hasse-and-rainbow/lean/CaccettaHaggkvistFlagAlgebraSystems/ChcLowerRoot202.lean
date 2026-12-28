import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support202 : supportedAt sample .back .blank .back := by decide +kernel

theorem symmetry202 : symmetricAt sample .back .blank .back := by decide +kernel

theorem marginal202 : marginal sample .back .blank .back = 224906623275435578 := by decide +kernel

theorem degree202 : degreeAt sample 4280427 12500000 .back .blank .back := by decide +kernel

end Chc.Lower
