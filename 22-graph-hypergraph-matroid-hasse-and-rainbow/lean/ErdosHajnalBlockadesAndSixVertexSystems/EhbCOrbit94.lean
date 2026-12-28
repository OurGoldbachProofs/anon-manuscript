import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 94 in binary order. -/
def tape5_94 : List Nat :=
  [5960368222, 5960369246, 5020845214, 5020845278, 5019010221, 5019010285, 3963880694,
    3963880702, 4989650093, 4989650157, 3934520566, 3934520574, 5002495411, 3929015739,
    2892236284, 1818756605, 5442667953, 3582201066, 2642676972, 2642676974, 2774797688,
    1818758521, 2774797692, 1818758525, 2745437560, 1804078457, 2745437564, 1804078461,
    1818758648, 1818758649, 745049594, 745049595]

theorem column5_94 : rowCheck 5 94 table6 tape5_94 = true := by
  decide +kernel

end Ehb
