import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

def tape2_0 : List Nat :=
  [4456448, 2621441, 2162689, 557059]

theorem column2_0 : rowCheck 2 0 table3 tape2_0 = true := by
  decide +kernel

def tape2_1 : List Nat :=
  [4456449, 4456451, 4227075, 4456455]

theorem column2_1 : rowCheck 2 1 table3 tape2_1 = true := by
  decide +kernel

end Ehb
