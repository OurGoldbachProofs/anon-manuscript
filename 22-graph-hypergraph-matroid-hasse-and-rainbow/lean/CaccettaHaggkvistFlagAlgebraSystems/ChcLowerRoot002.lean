import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support002 : supportedAt sample .blank .blank .back := by decide +kernel

theorem symmetry002 : symmetricAt sample .blank .blank .back := by decide +kernel

theorem marginal002 : marginal sample .blank .blank .back = 181211015773558702 := by decide +kernel

theorem degree002 : degreeAt sample 4280427 12500000 .blank .blank .back := by decide +kernel

end Chc.Lower
