import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support110 : supportedAt sample .arrow .arrow .blank := by decide +kernel

theorem symmetry110 : symmetricAt sample .arrow .arrow .blank := by decide +kernel

theorem marginal110 : marginal sample .arrow .arrow .blank = 3742007841533388 := by decide +kernel

theorem degree110 : degreeAt sample 4280427 12500000 .arrow .arrow .blank := by decide +kernel

end Chc.Lower
