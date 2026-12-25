import TwistCompatibility.Genus2.Curves.Checks
import TwistCompatibility.Genus2.Curves.CurveH
import TwistCompatibility.Genus2.Curves.CurveG
import TwistCompatibility.Genus2.Curves.CurveF
import TwistCompatibility.Genus2.Curves.CurveD

namespace TwistCompatibility.Genus2.Curves

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace CurveH

theorem verified : validated model charts = true := by decide +kernel

end CurveH

namespace CurveG

theorem verified : validated model charts = true := by decide +kernel

theorem witness_bound : bounded 40 (witness ++ witness.map (timesOmega 20)) = true := by
  decide +kernel

end CurveG

namespace CurveF

theorem verified : validated model charts = true := by decide +kernel

theorem witness_bound : bounded 40 (witness ++ witness.map (timesOmega 20)) = true := by
  decide +kernel

end CurveF

namespace CurveD

theorem verified : validated model charts = true := by decide +kernel

end CurveD

end TwistCompatibility.Genus2.Curves
