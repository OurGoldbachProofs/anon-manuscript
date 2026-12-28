import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support220 : supportedAt sample .back .back .blank := by decide +kernel

theorem symmetry220 : symmetricAt sample .back .back .blank := by decide +kernel

theorem marginal220 : marginal sample .back .back .blank = 4261250610490024 := by decide +kernel

theorem degree220 : degreeAt sample 4280427 12500000 .back .back .blank := by decide +kernel

end Chc.Lower
