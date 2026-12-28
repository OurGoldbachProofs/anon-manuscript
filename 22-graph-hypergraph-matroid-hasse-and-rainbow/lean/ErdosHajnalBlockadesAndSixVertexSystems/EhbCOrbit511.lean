import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 511 in binary order. -/
def tape5_511 : List Nat :=
  [5960368639, 5960369663, 5960140287, 5960371711, 5956470271, 5958536703, 5958077951,
    5960375807, 5912430527, 5929176959, 5928718207, 5020851967, 5923213183, 5019016959,
    5018558207, 5020852223, 5442668479, 5576855423, 5576396671, 4785970943, 5570891647,
    4784135935, 4783677183, 4785971199, 5512171518, 5663105019, 5662416891, 3963895775,
    5655076859, 3962060767, 3961602015, 3963895807]

theorem column5_511 : rowCheck 5 511 table6 tape5_511 = true := by
  decide +kernel

end Ehb
