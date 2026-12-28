import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 236 in binary order. -/
def tape5_236 : List Nat :=
  [5960368364, 5960369388, 5945459948, 5960371436, 5705073900, 5841095916, 5958077809,
    3963882876, 5645894892, 5929176433, 5796596972, 3934293372, 5655072113, 5020847980,
    5005938540, 2892238710, 5405508844, 5575019889, 5544971633, 4784131948, 5554375916,
    3574631804, 4648111980, 2771128182, 5509876972, 4574252908, 3500543356, 2711719798,
    3258322300, 2350223222, 2291044214, 745053931]

theorem column5_236 : rowCheck 5 236 table6 tape5_236 = true := by
  decide +kernel

end Ehb
