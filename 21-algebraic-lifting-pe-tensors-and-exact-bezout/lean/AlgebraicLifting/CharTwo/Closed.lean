import AlgebraicLifting.CharTwo.Assembly
import AlgebraicLifting.CharTwo.Compression
import AlgebraicLifting.CharTwo.FourierProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AlgebraicLifting.CharTwo.Frequency

/-- Both inputs of the original assembly are proved over all required fields. -/
theorem universalBinary_closed (k : ℕ) (D : Graph.Data (ZMod 2) k) : ∃ z, D.Good z :=
  universalBinary uniformPointCount_compressed uniformFourier_proved D


end AlgebraicLifting.CharTwo.Frequency
