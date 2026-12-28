import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 79 in binary order. -/
def tape5_79 : List Nat :=
  [5960368207, 5960369231, 3963880535, 3963880543, 3962045527, 3962045535, 3963880567,
    3963880575, 4989650091, 3934520555, 2877555949, 2877555951, 2872050925, 1816921327,
    1818756350, 1818756351, 4519888043, 3582199019, 2642674925, 2642674927, 2637169901,
    1699480815, 1701315838, 1701315839, 1818758378, 1818758379, 1818758382, 1818758383,
    1816923374, 1816923375, 1818758398, 1818758399]

theorem column5_79 : rowCheck 5 79 table6 tape5_79 = true := by
  decide +kernel

end Ehb
