import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 223 in binary order. -/
def tape5_223 : List Nat :=
  [5960368351, 5960369375, 5960139999, 5960371423, 5956470199, 3963882735, 3963653359,
    3963882751, 5912430007, 3934522607, 3934293231, 3934522623, 2892238329, 2892238331,
    2892008955, 2892238335, 5442667959, 3582201071, 3581971695, 3582201087, 2774797817,
    2774797819, 2774568443, 2774797823, 2745437689, 2745437691, 2745208315, 2745437695,
    2892242425, 2892242427, 2892013051, 2892242431]

theorem column5_223 : rowCheck 5 223 table6 tape5_223 = true := by
  decide +kernel

end Ehb
