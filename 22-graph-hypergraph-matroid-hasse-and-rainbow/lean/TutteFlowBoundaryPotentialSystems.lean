import TutteFlowBoundaryPotentialSystems.TfbAffineFlow
import TutteFlowBoundaryPotentialSystems.TfbCharges
import TutteFlowBoundaryPotentialSystems.TfbClosure
import TutteFlowBoundaryPotentialSystems.TfbGlue
import TutteFlowBoundaryPotentialSystems.TfbKocholGlobal
import TutteFlowBoundaryPotentialSystems.TfbMinority
import TutteFlowBoundaryPotentialSystems.TfbOdd
import TutteFlowBoundaryPotentialSystems.TfbPolynomial
import TutteFlowBoundaryPotentialSystems.TfbSeymour
import TutteFlowBoundaryPotentialSystems.TfbSharp
import TutteFlowBoundaryPotentialSystems.TfbWiring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

theorem sharpness_summary :
    (EdgeConnected tetra 3 ∧ ¬IntegerFlow tetra 3) ∧
    (EdgeConnected wheelFive 3 ∧ ¬IntegerFlow wheelFive 3) ∧
    (EdgeConnected cliqueRing 4 ∧ ¬GroupConnected cliqueRing (ZMod 3)) ∧
    (Bridgeless petersen ∧ ¬IntegerFlow petersen 4 ∧ IntegerFlow petersen 5) :=
  ⟨⟨tetra_connected, k4_no_three_flow⟩, ⟨wheel_connected, w5_no_three_flow⟩,
   ⟨clique_ring_four_connected, clique_ring_not_connected_group⟩,
   ⟨petersen_bridgeless, petersen_no_four_flow, petersen_five_flow⟩⟩

end Tfb
