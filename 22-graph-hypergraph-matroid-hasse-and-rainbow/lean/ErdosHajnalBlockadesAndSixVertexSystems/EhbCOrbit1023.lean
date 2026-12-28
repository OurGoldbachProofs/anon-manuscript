import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 1023 in binary order. -/
def tape5_1023 : List Nat :=
  [5960369151, 5960370175, 5960140799, 5960372223, 5956470783, 5958537215, 5958078463,
    5960376319, 5912430591, 5929177087, 5928718335, 5945696255, 5923213311, 5942026239,
    5941338111, 5960384511, 5442668543, 5576855551, 5576396799, 5710815231, 5570891775,
    5707145215, 5706457087, 5842943999, 5512171519, 5663105023, 5662416895, 5813583871,
    5655076863, 5808078847, 5807161343, 5960400895]

theorem column5_1023 : rowCheck 5 1023 table6 tape5_1023 = true := by
  decide +kernel

end Ehb
