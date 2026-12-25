import TwistCompatibility.Elliptic.Boundary.Profiles

namespace TwistCompatibility.Elliptic.Boundary
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
theorem selected_ok : selected.all eligible = true := by decide +kernel
theorem dyadic_test : (List.range 56).all dyadicOK = true := by decide +kernel
theorem profile_test : ((List.range 112).map profile).all goodProfile = true := by decide +kernel
end TwistCompatibility.Elliptic.Boundary
