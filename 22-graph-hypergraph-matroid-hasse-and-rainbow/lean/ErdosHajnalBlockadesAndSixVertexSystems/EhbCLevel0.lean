import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

def tape0_0 : List Nat :=
  [0]

theorem column0_0 : rowCheck 0 0 table1 tape0_0 = true := by
  decide +kernel

end Ehb
