import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 11 in binary order. -/
def tape5_11 : List Nat :=
  [5960368139, 5020844107, 2892234829, 2892234831, 2888564813, 2888564815, 1818755166,
    1818755167, 2844524621, 2844524623, 1804075102, 1804075103, 1800405086, 1800405087,
    1818755294, 1818755295, 2374763596, 1435239501, 1569195094, 1569195095, 1565525078,
    1565525079, 1701315742, 1701315743, 1521484886, 1521484887, 1671955614, 1671955615,
    1666450590, 1666450591, 745047262, 745047263]

theorem column5_11 : rowCheck 5 11 table6 tape5_11 = true := by
  decide +kernel

end Ehb
