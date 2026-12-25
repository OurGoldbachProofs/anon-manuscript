import TwistCompatibility.Upstream.Assembly
import TwistCompatibility.Upstream.PointCountProof
import TwistCompatibility.Upstream.FourierProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TwistCompatibility.Upstream.Frequency

/-- Both inputs of the original assembly are proved over all required fields. -/
theorem universalBinary_closed (k : ℕ) (D : Graph.Data (ZMod 2) k) : ∃ z, D.Good z :=
  universalBinary uniformPointCount_proved uniformFourier_proved D


end TwistCompatibility.Upstream.Frequency
