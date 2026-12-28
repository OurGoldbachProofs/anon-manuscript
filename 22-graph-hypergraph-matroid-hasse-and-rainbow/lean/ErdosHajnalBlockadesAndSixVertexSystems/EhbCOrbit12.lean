import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 12 in binary order. -/
def tape5_12 : List Nat :=
  [5960368140, 5020844108, 5005934668, 2892234838, 5000429644, 2888564822, 3963879540,
    1818755189, 4970610764, 3934290036, 2843836502, 1803616373, 2836496470, 1796276341,
    1751777397, 745046251, 3582198944, 1701315745, 1671496865, 745047203, 724632737,
    743212195, 745047210, 745047211, 694813857, 730137770, 713393315, 730137771, 707888291,
    724632747, 694813867, 745047275]

theorem column5_12 : rowCheck 5 12 table6 tape5_12 = true := by
  decide +kernel

end Ehb
