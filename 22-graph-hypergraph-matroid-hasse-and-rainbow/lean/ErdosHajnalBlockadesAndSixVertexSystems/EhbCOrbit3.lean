import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 3 in binary order. -/
def tape5_3 : List Nat :=
  [5960368131, 3963879435, 2892234765, 2892234767, 2888564749, 2888564751, 1818755102,
    1818755103, 2844524620, 1787560013, 1804075094, 1804075095, 1800405078, 1800405079,
    745046110, 745046111, 2374762572, 1435238477, 1569194070, 1569194071, 1565524054,
    1565524055, 627605598, 627605599, 1521484884, 1521484885, 745047126, 745047127,
    743212118, 743212119, 745047134, 745047135]

theorem column5_3 : rowCheck 5 3 table6 tape5_3 = true := by
  decide +kernel

end Ehb
