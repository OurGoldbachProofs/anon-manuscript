import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 77 in binary order. -/
def tape5_77 : List Nat :=
  [5960368205, 5960369229, 3963880533, 2892235863, 3962045526, 3962045534, 3963880565,
    2892235895, 3934520483, 3934520491, 2877555885, 2877555887, 1816921324, 1816921325,
    1818756342, 1818756343, 3582198947, 3582198955, 2642674861, 2642674863, 1699480812,
    1699480813, 1701315830, 1701315831, 2745206193, 2745206197, 2745206195, 2745206199,
    1816923372, 1816923373, 745049326, 745049327]

theorem column5_77 : rowCheck 5 77 table6 tape5_77 = true := by
  decide +kernel

end Ehb
