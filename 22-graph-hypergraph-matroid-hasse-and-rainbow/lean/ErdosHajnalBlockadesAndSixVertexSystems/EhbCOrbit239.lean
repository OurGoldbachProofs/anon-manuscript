import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 239 in binary order. -/
def tape5_239 : List Nat :=
  [5960368367, 5960369391, 5960140023, 5960371439, 5839029495, 5841095919, 3963882871,
    3963882879, 5912430013, 5006167419, 5005938045, 5006167547, 5020847919, 5020847983,
    3963883383, 3963883391, 5440832957, 4650175867, 4784131887, 4784131951, 4648111485,
    4650175995, 3844607863, 3844607871, 5512171382, 2877562603, 2877562605, 2877562607,
    2637176557, 1699487471, 1818763006, 1818763007]

theorem column5_239 : rowCheck 5 239 table6 tape5_239 = true := by
  decide +kernel

end Ehb
