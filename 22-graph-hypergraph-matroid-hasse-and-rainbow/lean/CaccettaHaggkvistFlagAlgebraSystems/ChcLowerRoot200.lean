import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support200 : supportedAt sample .back .blank .blank := by decide +kernel

theorem symmetry200 : symmetricAt sample .back .blank .blank := by decide +kernel

theorem marginal200 : marginal sample .back .blank .blank = 181211015773558702 := by decide +kernel

theorem degree200 : degreeAt sample 4280427 12500000 .back .blank .blank := by decide +kernel

end Chc.Lower
