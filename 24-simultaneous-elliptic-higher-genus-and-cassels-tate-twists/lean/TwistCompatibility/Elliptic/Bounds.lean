import TwistCompatibility.Elliptic.Obstructions

namespace TwistCompatibility.Elliptic.Descent
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem starLeft : boundCheck starA 3 false = true := by decide +kernel

theorem starRight : boundCheck starB 3 true = true := by decide +kernel

theorem pairLeft : boundCheck pairA 4 false = true := by decide +kernel

theorem pairRight : boundCheck pairB 4 true = true := by decide +kernel

end TwistCompatibility.Elliptic.Descent
