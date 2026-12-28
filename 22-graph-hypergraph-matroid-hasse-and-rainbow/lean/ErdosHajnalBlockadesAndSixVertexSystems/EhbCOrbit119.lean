import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 119 in binary order. -/
def tape5_119 : List Nat :=
  [5960368247, 5960369271, 5960139951, 5020845303, 5956469935, 5019010295, 5020845495,
    3963880895, 4989650110, 4989650174, 5006165437, 5006165501, 5002495421, 5002495485,
    5020846007, 3963881407, 5440374204, 4783673127, 4649487737, 1818758959, 4647652729,
    1816923951, 4649487865, 1818758975, 1787563884, 1787563885, 1804078966, 1804078967,
    1800408950, 1800408951, 745049982, 745049983]

theorem column5_119 : rowCheck 5 119 table6 tape5_119 = true := by
  decide +kernel

end Ehb
