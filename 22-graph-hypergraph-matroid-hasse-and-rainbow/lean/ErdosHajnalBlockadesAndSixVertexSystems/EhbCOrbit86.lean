import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 86 in binary order. -/
def tape5_86 : List Nat :=
  [5960368214, 5960369238, 5842699350, 3963880606, 5956469923, 3963880622, 3846210734,
    3963880638, 4989650092, 3934520556, 3934520564, 2877555958, 5002495409, 1818756537,
    2892236220, 1818756541, 4519429292, 3581969652, 3581969644, 2642445558, 4649485745,
    2774566332, 1700857273, 1700857277, 2745437552, 1804078449, 1568738673, 745049459,
    745049464, 745049465, 627379577, 745049467]

theorem column5_86 : rowCheck 5 86 table6 tape5_86 = true := by
  decide +kernel

end Ehb
