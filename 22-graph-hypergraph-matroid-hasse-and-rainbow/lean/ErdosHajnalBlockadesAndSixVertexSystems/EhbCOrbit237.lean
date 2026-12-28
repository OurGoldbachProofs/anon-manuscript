import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 237 in binary order. -/
def tape5_237 : List Nat :=
  [5960368365, 5960369389, 5945459949, 5960371437, 5839029494, 5841095918, 5020618099,
    3963882877, 5780079862, 5006167411, 5796596974, 3934293373, 5020847917, 5020847981,
    5005938541, 2892238711, 5440832953, 5575019897, 5544971641, 4784131950, 4648111484,
    4650175994, 3844607862, 3844607870, 4574252412, 3785428854, 4590767610, 3785428862,
    1699487468, 1699487469, 730144493, 745053935]

theorem column5_237 : rowCheck 5 237 table6 tape5_237 = true := by
  decide +kernel

end Ehb
