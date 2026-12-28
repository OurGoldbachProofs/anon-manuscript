import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 116 in binary order. -/
def tape5_116 : List Nat :=
  [5960368244, 5960369268, 5960139946, 5020845300, 5956469930, 5019010292, 5020845492,
    3963880892, 5912429738, 4989650164, 5006165428, 3934520764, 5002495412, 3929015740,
    5020846004, 1818757045, 5423629428, 5576855329, 4349920500, 745049891, 4348085492,
    743214883, 3292956092, 2770439975, 4318725364, 713854755, 3263595964, 2711719719,
    3258090940, 2702544679, 1147832245, 745049963]

theorem column5_116 : rowCheck 5 116 table6 tape5_116 = true := by
  decide +kernel

end Ehb
