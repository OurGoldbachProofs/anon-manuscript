import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 75 in binary order. -/
def tape5_75 : List Nat :=
  [5960368203, 5960369227, 2892235853, 2892235855, 2888565837, 2888565839, 1818756190,
    1818756191, 2844525645, 2844525647, 1804076126, 1804076127, 1800406110, 1800406111,
    1818756318, 1818756319, 2374763597, 2374763599, 1569195102, 1569195103, 1565525086,
    1565525087, 1701315806, 1701315807, 1521484894, 1521484895, 1671955678, 1671955679,
    1666450654, 1666450655, 1818758366, 1818758367]

theorem column5_75 : rowCheck 5 75 table6 tape5_75 = true := by
  decide +kernel

end Ehb
