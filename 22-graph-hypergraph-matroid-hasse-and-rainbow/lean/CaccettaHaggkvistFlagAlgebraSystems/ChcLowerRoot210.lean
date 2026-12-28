import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support210 : supportedAt sample .back .arrow .blank := by decide +kernel

theorem symmetry210 : symmetricAt sample .back .arrow .blank := by decide +kernel

theorem marginal210 : marginal sample .back .arrow .blank = 224906623275435578 := by decide +kernel

theorem degree210 : degreeAt sample 4280427 12500000 .back .arrow .blank := by decide +kernel

end Chc.Lower
