import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support222 : supportedAt sample .back .back .back := by decide +kernel

theorem symmetry222 : symmetricAt sample .back .back .back := by decide +kernel

theorem marginal222 : marginal sample .back .back .back = 221288097072054994 := by decide +kernel

theorem degree222 : degreeAt sample 4280427 12500000 .back .back .back := by decide +kernel

end Chc.Lower
