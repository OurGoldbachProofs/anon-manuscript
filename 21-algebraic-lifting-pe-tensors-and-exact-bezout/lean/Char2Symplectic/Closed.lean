import Char2Symplectic.Universal.Assembly
import Char2Symplectic.Universal.PointCountProof
import Char2Symplectic.Universal.FourierProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Frequency

/-- Both inputs of the original assembly are proved over all required fields. -/
theorem universalBinary_closed (k : ℕ) (D : Graph.Data (ZMod 2) k) : ∃ z, D.Good z :=
  universalBinary uniformPointCount_proved uniformFourier_proved D

#check (uniformPointCount_proved : UniformPointCount)
#check (uniformFourier_proved : UniformFourier)
#check (universalBinary_closed : ∀ k (D : Graph.Data (ZMod 2) k), ∃ z, D.Good z)
#print axioms uniformPointCount_proved
#print axioms uniformFourier_proved
#print axioms universalBinary_closed

end Char2Symplectic.Universal.Frequency
