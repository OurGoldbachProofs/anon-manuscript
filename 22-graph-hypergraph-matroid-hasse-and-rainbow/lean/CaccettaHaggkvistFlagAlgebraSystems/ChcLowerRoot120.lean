import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support120 : supportedAt sample .arrow .back .blank := by decide +kernel

theorem symmetry120 : symmetricAt sample .arrow .back .blank := by decide +kernel

theorem marginal120 : marginal sample .arrow .back .blank = 224906623275435578 := by decide +kernel

theorem degree120 : degreeAt sample 4280427 12500000 .arrow .back .blank := by decide +kernel

end Chc.Lower
