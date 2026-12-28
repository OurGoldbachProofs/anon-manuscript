import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support012 : supportedAt sample .blank .arrow .back := by decide +kernel

theorem symmetry012 : symmetricAt sample .blank .arrow .back := by decide +kernel

theorem marginal012 : marginal sample .blank .arrow .back = 224906623275435578 := by decide +kernel

theorem degree012 : degreeAt sample 4280427 12500000 .blank .arrow .back := by decide +kernel

end Chc.Lower
