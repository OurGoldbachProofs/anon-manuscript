import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveScore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

theorem verify10 : testGroup10 score := by decide +kernel

end Chc.Five
