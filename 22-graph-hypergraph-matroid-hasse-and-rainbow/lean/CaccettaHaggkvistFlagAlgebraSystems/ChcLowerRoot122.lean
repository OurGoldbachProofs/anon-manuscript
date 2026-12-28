import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support122 : supportedAt sample .arrow .back .back := by decide +kernel

theorem symmetry122 : symmetricAt sample .arrow .back .back := by decide +kernel

theorem marginal122 : marginal sample .arrow .back .back = 221288097072054994 := by decide +kernel

theorem degree122 : degreeAt sample 4280427 12500000 .arrow .back .back := by decide +kernel

end Chc.Lower
