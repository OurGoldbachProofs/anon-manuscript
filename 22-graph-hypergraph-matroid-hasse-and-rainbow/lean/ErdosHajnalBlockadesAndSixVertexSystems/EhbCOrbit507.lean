import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 507 in binary order. -/
def tape5_507 : List Nat :=
  [5960368635, 5960369659, 5960140285, 5960371707, 5956470269, 5958536699, 5958077950,
    5960375803, 5646353917, 5663100411, 5928718199, 5945695983, 5923213175, 5942025967,
    5018558206, 5020852219, 5411472893, 5545659899, 5576396663, 5710814959, 5570891639,
    5707144943, 4783677182, 4785971195, 5512171006, 5663104507, 4440530686, 4591460347,
    4436860670, 4587790331, 1818771422, 1818771423]

theorem column5_507 : rowCheck 5 507 table6 tape5_507 = true := by
  decide +kernel

end Ehb
