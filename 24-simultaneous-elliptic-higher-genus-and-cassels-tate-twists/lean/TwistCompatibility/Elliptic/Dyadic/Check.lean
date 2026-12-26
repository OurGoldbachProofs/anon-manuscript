import TwistCompatibility.Elliptic.Dyadic.Calculation

namespace TwistCompatibility.Elliptic.Dyadic
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem regroup : profiles.Perm ungroup := by decide +kernel

theorem five : groups.all (fun a => (List.range 8).all fun t =>
    let x := shifted a.1 t
    5 ≤ Boundary.mass (x.1 ||| x.2)) = true := by decide +kernel

theorem all_four : groupedCount = 29315 := by decide +kernel

end TwistCompatibility.Elliptic.Dyadic
