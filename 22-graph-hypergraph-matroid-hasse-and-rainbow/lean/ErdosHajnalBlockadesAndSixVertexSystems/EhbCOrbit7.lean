import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 7 in binary order. -/
def tape5_7 : List Nat :=
  [5960368135, 3963879439, 3963650063, 3963879455, 3959980047, 3962044447, 3961585695,
    3963879487, 4972904564, 745046133, 744816757, 745046135, 741146741, 743211127,
    742752375, 745046143, 4385702004, 627605621, 627376245, 627605623, 623706229, 625770615,
    625311863, 627605631, 745047156, 745047157, 744817781, 745047159, 741147765, 743212151,
    742753399, 745047167]

theorem column5_7 : rowCheck 5 7 table6 tape5_7 = true := by
  decide +kernel

end Ehb
