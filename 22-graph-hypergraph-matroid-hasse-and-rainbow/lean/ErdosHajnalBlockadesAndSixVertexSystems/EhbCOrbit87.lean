import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 87 in binary order. -/
def tape5_87 : List Nat :=
  [5960368215, 5960369239, 5842699351, 3963880607, 3963880615, 3963880623, 3846210735,
    3963880639, 4989650094, 3934520557, 3934520565, 2877555959, 2892236217, 2892236219,
    2892236221, 2892236223, 4519429294, 3581969653, 3581969645, 2642445559, 2774566329,
    2774566333, 2774566331, 2774566335, 2745437553, 2745437555, 2627767667, 2745437559,
    745049468, 745049469, 627379581, 745049471]

theorem column5_87 : rowCheck 5 87 table6 tape5_87 = true := by
  decide +kernel

end Ehb
