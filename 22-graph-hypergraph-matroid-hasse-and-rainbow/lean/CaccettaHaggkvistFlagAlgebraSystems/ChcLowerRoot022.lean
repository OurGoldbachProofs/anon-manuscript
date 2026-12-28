import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support022 : supportedAt sample .blank .back .back := by decide +kernel

theorem symmetry022 : symmetricAt sample .blank .back .back := by decide +kernel

theorem marginal022 : marginal sample .blank .back .back = 3742007841533388 := by decide +kernel

theorem degree022 : degreeAt sample 4280427 12500000 .blank .back .back := by decide +kernel

end Chc.Lower
