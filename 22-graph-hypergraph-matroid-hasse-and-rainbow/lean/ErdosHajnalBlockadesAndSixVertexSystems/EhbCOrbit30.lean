import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 30 in binary order. -/
def tape5_30 : List Nat :=
  [5960368158, 5020844126, 5020614750, 5020844254, 4983685214, 5019009261, 5018550509,
    3963879678, 4969005150, 4989649133, 4989190381, 3934519550, 4983685342, 3910205694,
    3909746942, 745046523, 5442667952, 745047473, 744818097, 745047475, 707888561,
    745047481, 744818105, 745047483, 693208497, 730367417, 730138041, 730367419, 707888563,
    707888571, 707659195, 745047547]

theorem column5_30 : rowCheck 5 30 table6 tape5_30 = true := by
  decide +kernel

end Ehb
