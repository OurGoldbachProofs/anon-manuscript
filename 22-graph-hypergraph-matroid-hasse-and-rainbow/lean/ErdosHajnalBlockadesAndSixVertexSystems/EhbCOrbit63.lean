import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 63 in binary order. -/
def tape5_63 : List Nat :=
  [5960368191, 5020844159, 5020614783, 5020844287, 5016944767, 5019009279, 5018550527,
    5020844543, 4972904575, 4989649151, 4989190399, 5006164479, 4983685375, 5002494463,
    5001806335, 5020845055, 5442668468, 745047989, 744818613, 745047991, 741148597,
    743212983, 742754231, 745047999, 697108405, 713852855, 713394103, 730367935, 707889079,
    726697919, 726009791, 745048063]

theorem column5_63 : rowCheck 5 63 table6 tape5_63 = true := by
  decide +kernel

end Ehb
