import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 117 in binary order. -/
def tape5_117 : List Nat :=
  [5960368245, 5960369269, 5960139947, 5020845301, 5956469934, 5019010294, 5020845493,
    3963880893, 5912429742, 4989650166, 5006165429, 3934520765, 5002495420, 5002495484,
    5020846005, 2892236727, 5423629556, 5576855331, 5557587178, 1818758951, 4647652721,
    1816923949, 3575778681, 745049903, 4574252401, 1787563821, 3517058425, 730369839,
    745049964, 745049965, 745049966, 745049967]

theorem column5_117 : rowCheck 5 117 table6 tape5_117 = true := by
  decide +kernel

end Ehb
