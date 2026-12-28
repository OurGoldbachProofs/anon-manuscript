import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

theorem support011 : supportedAt sample .blank .arrow .arrow := by decide +kernel

theorem symmetry011 : symmetricAt sample .blank .arrow .arrow := by decide +kernel

theorem marginal011 : marginal sample .blank .arrow .arrow = 4261250610490024 := by decide +kernel

theorem degree011 : degreeAt sample 4280427 12500000 .blank .arrow .arrow := by decide +kernel

end Chc.Lower
