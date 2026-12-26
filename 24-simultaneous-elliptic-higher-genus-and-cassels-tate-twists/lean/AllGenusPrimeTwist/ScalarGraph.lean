import AllGenusPrimeTwist.Assembly
import AllGenusPrimeTwist.PointCountProof
import AllGenusPrimeTwist.FourierProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusPrimeTwist.Frequency

/-- Both inputs of the original assembly are proved over all required fields. -/
theorem universalBinary_closed (k : ℕ) (D : Graph.Data (ZMod 2) k) : ∃ z, D.Good z :=
  universalBinary uniformPointCount_proved uniformFourier_proved D


end AllGenusPrimeTwist.Frequency
