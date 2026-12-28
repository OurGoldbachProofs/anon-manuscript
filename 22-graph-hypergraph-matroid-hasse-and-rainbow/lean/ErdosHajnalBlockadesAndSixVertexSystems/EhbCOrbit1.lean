import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 1 in binary order. -/
def tape5_1 : List Nat :=
  [5960368129, 2892234755, 2892005379, 2892234759, 2888564748, 1816920077, 744816653,
    745046031, 2844524556, 1787559949, 730136589, 730365967, 745046092, 745046093,
    744816717, 745046095, 2374762508, 1435238413, 495255565, 495484943, 627605580,
    627605581, 627376205, 627605583, 598245452, 598245453, 598016077, 598245455, 745047116,
    745047117, 744817741, 745047119]

theorem column5_1 : rowCheck 5 1 table6 tape5_1 = true := by
  decide +kernel

end Ehb
