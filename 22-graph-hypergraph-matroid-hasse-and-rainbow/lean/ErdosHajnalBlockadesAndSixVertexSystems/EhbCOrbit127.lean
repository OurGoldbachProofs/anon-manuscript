import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 127 in binary order. -/
def tape5_127 : List Nat :=
  [5960368255, 5960369279, 5020845247, 5020845311, 5019010239, 5019010303, 5020845503,
    5020845567, 4989650111, 4989650175, 5006165439, 5006165503, 5002495423, 5002495487,
    5020846015, 5020846079, 5442668469, 5576855403, 1818759022, 1818759023, 1816924014,
    1816924015, 1818759038, 1818759039, 1787563886, 1787563887, 1804078974, 1804078975,
    1800408958, 1800408959, 1818759166, 1818759167]

theorem column5_127 : rowCheck 5 127 table6 tape5_127 = true := by
  decide +kernel

end Ehb
