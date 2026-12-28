import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 255 in binary order. -/
def tape5_255 : List Nat :=
  [5960368383, 5960369407, 5960140031, 5960371455, 5956470207, 5020847487, 5020618111,
    5020847615, 5912430015, 5006167423, 5005938047, 5006167551, 5020847935, 5020847999,
    5020618623, 5020848127, 5442668471, 5576855407, 5576396655, 4785970911, 5570891646,
    3846446831, 3846217455, 3846446847, 5512171390, 3802406639, 3802177263, 2877562623,
    2892242937, 2892242939, 2892013563, 2892242943]

theorem column5_255 : rowCheck 5 255 table6 tape5_255 = true := by
  decide +kernel

end Ehb
