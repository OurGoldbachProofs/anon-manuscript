import TwistCompatibility.Elliptic.Boundary.FirstHalf
import TwistCompatibility.Elliptic.Boundary.SecondHalf

namespace TwistCompatibility.Elliptic.Boundary

theorem check_all : ((List.range 112).map profile).all checkProfile = true := by
  rw [show List.range 112 = List.range 56 ++ List.range' 56 56 by decide +kernel,
    List.map_append,List.all_append,even_part,odd_part]
  rfl

end TwistCompatibility.Elliptic.Boundary
