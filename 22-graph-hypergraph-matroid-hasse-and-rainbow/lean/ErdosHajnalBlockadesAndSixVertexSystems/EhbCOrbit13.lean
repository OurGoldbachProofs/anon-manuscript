import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 13 in binary order. -/
def tape5_13 : List Nat :=
  [5960368141, 5020844109, 5005934669, 2892234839, 3962044502, 3962044510, 3963879541,
    2892234871, 3917545558, 3934290037, 3917545566, 2877325431, 1816920300, 1816920301,
    730136813, 745046255, 3582198945, 2642674851, 2627765411, 2642674855, 1699480748,
    1699480749, 745047214, 745047215, 730137772, 730137774, 730137773, 730137775, 745047276,
    745047277, 730137837, 745047279]

theorem column5_13 : rowCheck 5 13 table6 tape5_13 = true := by
  decide +kernel

end Ehb
