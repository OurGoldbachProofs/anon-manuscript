import TwistCompatibility.Elliptic.Boundary.Profiles

namespace TwistCompatibility.Elliptic.Boundary
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
theorem odd_part : ((List.range' 56 56).map profile).all checkProfile = true := by decide +kernel
end TwistCompatibility.Elliptic.Boundary
