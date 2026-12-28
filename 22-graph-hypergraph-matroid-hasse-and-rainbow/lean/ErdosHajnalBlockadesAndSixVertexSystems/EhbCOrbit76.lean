import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 76 in binary order. -/
def tape5_76 : List Nat :=
  [5960368204, 5960369228, 3963880532, 2892235862, 3962045524, 2888565846, 3963880564,
    1818756213, 4989650081, 3934520490, 2877555884, 2877555886, 2872050860, 2872050862,
    1818756340, 1818756341, 4519888033, 3582198954, 2642674860, 2642674862, 2637169836,
    2637169838, 1701315828, 1701315829, 2745206192, 2745206196, 1671497137, 1671497141,
    1662322097, 1662322101, 745049322, 745049323]

theorem column5_76 : rowCheck 5 76 table6 tape5_76 = true := by
  decide +kernel

end Ehb
