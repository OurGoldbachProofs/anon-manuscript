import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 222 in binary order. -/
def tape5_222 : List Nat :=
  [5960368350, 5960369374, 5960139998, 5960371422, 5956470195, 3963882734, 3963653358,
    3963882750, 5912430003, 3934522606, 3934293230, 3934522622, 2892238328, 2892238330,
    2892008954, 2892238334, 5442667955, 3582201070, 3581971694, 3582201086, 2774797816,
    2774797818, 2774568442, 2774797822, 2745437688, 2745437690, 2745208314, 2745437694,
    2892242424, 1818762745, 1818303993, 745053691]

theorem column5_222 : rowCheck 5 222 table6 tape5_222 = true := by
  decide +kernel

end Ehb
