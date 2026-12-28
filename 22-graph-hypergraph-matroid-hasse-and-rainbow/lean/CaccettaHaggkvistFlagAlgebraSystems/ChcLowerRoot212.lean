import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support212 : supportedAt sample .back .arrow .back := by decide +kernel

theorem symmetry212 : symmetricAt sample .back .arrow .back := by decide +kernel

theorem marginal212 : marginal sample .back .arrow .back = 0 := by decide +kernel

theorem degree212 : degreeAt sample 4280427 12500000 .back .arrow .back := by decide +kernel

end Chc.Lower
