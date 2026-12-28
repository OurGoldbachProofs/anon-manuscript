import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 31 in binary order. -/
def tape5_31 : List Nat :=
  [5960368159, 5020844127, 5020614751, 5020844255, 5016944759, 3963879663, 3963650287,
    3963879679, 4972904567, 3934519535, 3934290159, 3934519551, 4983685374, 2892235259,
    2892005883, 2892235263, 5442667956, 745047477, 744818101, 745047479, 745047484,
    745047485, 744818109, 745047487, 730367420, 730367421, 730138045, 730367423, 745047548,
    745047549, 744818173, 745047551]

theorem column5_31 : rowCheck 5 31 table6 tape5_31 = true := by
  decide +kernel

end Ehb
