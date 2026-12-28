import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

def tape3_0 : List Nat :=
  [54788096, 23592961, 23134209, 6848515, 17629185, 5013507, 4554755, 6848523]

theorem column3_0 : rowCheck 3 0 table4 tape3_0 = true := by
  decide +kernel

def tape3_1 : List Nat :=
  [54788097, 40108035, 39878659, 40108039, 36438028, 21757965, 6619149, 6848527]

theorem column3_1 : rowCheck 3 1 table4 tape3_1 = true := by
  decide +kernel

def tape3_3 : List Nat :=
  [54788099, 54788107, 40108045, 40108047, 36438029, 36438031, 23592990, 23592991]

theorem column3_3 : rowCheck 3 3 table4 tape3_3 = true := by
  decide +kernel

def tape3_7 : List Nat :=
  [54788103, 54788111, 54558735, 54788127, 50888719, 52953119, 52494367, 54788159]

theorem column3_7 : rowCheck 3 7 table4 tape3_7 = true := by
  decide +kernel

end Ehb
