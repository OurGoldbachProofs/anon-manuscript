import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support000 : supportedAt sample .blank .blank .blank := by decide +kernel

theorem symmetry000 : symmetricAt sample .blank .blank .blank := by decide +kernel

theorem marginal000 : marginal sample .blank .blank .blank = 15555807917631000 := by decide +kernel

theorem degree000 : degreeAt sample 4280427 12500000 .blank .blank .blank := by decide +kernel

end Chc.Lower
