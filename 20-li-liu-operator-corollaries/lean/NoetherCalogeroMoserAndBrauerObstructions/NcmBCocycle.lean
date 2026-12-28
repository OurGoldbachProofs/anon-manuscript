import NoetherCalogeroMoserAndBrauerObstructions.NcmBCoordinates
import NoetherCalogeroMoserAndBrauerObstructions.NcmBPhases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

/-- The multiplier of Kobayashi and Watanabe (101), in additive notation. -/
noncomputable def brauerAlpha (g h : Brauer64) : BrauerPhase :=
  brauerEmbed (g.m * brauerLow h.l)

theorem brauerAlpha_cocycle : IsPhaseCocycle brauerAlpha := by
  intro g h i
  unfold brauerAlpha
  rw [brauerLow_mul, brauerMiddle_mul, ← map_add, ← map_add]
  congr 1
  ring

theorem brauerAlpha_symmetric (g h : Brauer64) (e : g*h = h*g) :
    brauerAlpha g h = brauerAlpha h g := by
  unfold brauerAlpha
  rw [brauerCoordinate_symm e]

theorem brauerAlpha_two_torsion (g h : Brauer64) :
    brauerAlpha g h + brauerAlpha g h = 0 := by
  unfold brauerAlpha
  rw [← map_add, brauerBit_double, map_zero]

end NoetherCalogeroMoserAndBrauerObstructions
