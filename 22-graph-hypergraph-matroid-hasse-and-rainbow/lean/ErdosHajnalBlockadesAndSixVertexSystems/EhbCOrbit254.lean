import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 254 in binary order. -/
def tape5_254 : List Nat :=
  [5960368382, 5960369406, 5960140030, 5960371454, 5956470203, 5958536573, 5958077821,
    5020847614, 5912430011, 5929176445, 5928717693, 5006167550, 5655072249, 5020847998,
    5020618622, 5020848126, 5405509116, 5576855405, 5576396653, 4785970910, 5537631738,
    4784135917, 4783677165, 3846446846, 5508271610, 4725415661, 4724956909, 2877562622,
    5655076345, 1818763257, 1818304505, 745054203]

theorem column5_254 : rowCheck 5 254 table6 tape5_254 = true := by
  decide +kernel

end Ehb
