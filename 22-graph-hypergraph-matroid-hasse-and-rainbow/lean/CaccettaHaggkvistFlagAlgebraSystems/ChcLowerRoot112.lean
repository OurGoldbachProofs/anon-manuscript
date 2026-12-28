import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support112 : supportedAt sample .arrow .arrow .back := by decide +kernel

theorem symmetry112 : symmetricAt sample .arrow .arrow .back := by decide +kernel

theorem marginal112 : marginal sample .arrow .arrow .back = 221288097072054994 := by decide +kernel

theorem degree112 : degreeAt sample 4280427 12500000 .arrow .arrow .back := by decide +kernel

end Chc.Lower
