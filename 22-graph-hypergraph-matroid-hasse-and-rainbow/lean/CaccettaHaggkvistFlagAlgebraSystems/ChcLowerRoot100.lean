import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support100 : supportedAt sample .arrow .blank .blank := by decide +kernel

theorem symmetry100 : symmetricAt sample .arrow .blank .blank := by decide +kernel

theorem marginal100 : marginal sample .arrow .blank .blank = 181211015773558702 := by decide +kernel

theorem degree100 : degreeAt sample 4280427 12500000 .arrow .blank .blank := by decide +kernel

end Chc.Lower
