import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 0 in binary order. -/
def tape5_0 : List Nat :=
  [5960368128, 1818755073, 1818296321, 745046019, 1812791297, 743211011, 742752259, 745046027,
    1754071041, 713850883, 713392131, 730365963, 707887107, 726695947, 726007819, 745046091,
    1166868481, 361529347, 361070595, 495484939, 355565571, 491814923, 491126795, 627605579,
    296845315, 447774731, 447086603, 598245451, 439746571, 592740427, 591822923, 745047115]

theorem column5_0 : rowCheck 5 0 table6 tape5_0 = true := by
  decide +kernel

end Ehb
