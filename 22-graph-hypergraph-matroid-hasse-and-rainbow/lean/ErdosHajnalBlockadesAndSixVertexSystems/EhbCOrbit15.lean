import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 15 in binary order. -/
def tape5_15 : List Nat :=
  [5960368143, 5020844111, 3963879511, 3963879519, 3962044503, 3962044511, 3963879543,
    3963879551, 4972904565, 3934519531, 2877554925, 2877554927, 2872049901, 1816920303,
    1818755326, 1818755327, 4519888042, 1701315755, 1701315758, 1701315759, 1699480750,
    1699480751, 1701315774, 1701315775, 745047284, 745047285, 745047286, 745047287,
    743212278, 743212279, 745047294, 745047295]

theorem column5_15 : rowCheck 5 15 table6 tape5_15 = true := by
  decide +kernel

end Ehb
