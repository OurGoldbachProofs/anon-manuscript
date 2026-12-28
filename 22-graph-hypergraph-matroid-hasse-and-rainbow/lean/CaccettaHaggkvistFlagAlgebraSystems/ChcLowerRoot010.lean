import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support010 : supportedAt sample .blank .arrow .blank := by decide +kernel

theorem symmetry010 : symmetricAt sample .blank .arrow .blank := by decide +kernel

theorem marginal010 : marginal sample .blank .arrow .blank = 181211015773558702 := by decide +kernel

theorem degree010 : degreeAt sample 4280427 12500000 .blank .arrow .blank := by decide +kernel

end Chc.Lower
