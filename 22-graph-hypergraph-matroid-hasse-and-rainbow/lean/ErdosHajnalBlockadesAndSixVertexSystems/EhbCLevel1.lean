import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

def tape1_0 : List Nat :=
  [262144, 262145]

theorem column1_0 : rowCheck 1 0 table2 tape1_0 = true := by
  decide +kernel

end Ehb
