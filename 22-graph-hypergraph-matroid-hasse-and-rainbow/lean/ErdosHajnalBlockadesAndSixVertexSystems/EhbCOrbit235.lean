import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 235 in binary order. -/
def tape5_235 : List Nat :=
  [5960368363, 5960369387, 5960140021, 5960371435, 5839029493, 5841095915, 3963882867,
    3963882875, 5780309237, 5797055723, 3934522739, 3934522747, 5923213095, 5020847979,
    2892238701, 2892238703, 5424317685, 5558504683, 5576396583, 4784131947, 3576696179,
    3576696187, 2771128173, 2771128175, 3517975923, 3517975931, 2712407917, 2712407919,
    2356416365, 2356416367, 1818762974, 1818762975]

theorem column5_235 : rowCheck 5 235 table6 tape5_235 = true := by
  decide +kernel

end Ehb
