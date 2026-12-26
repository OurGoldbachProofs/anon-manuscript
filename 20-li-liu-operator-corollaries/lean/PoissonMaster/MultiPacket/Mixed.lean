import PoissonMaster.MultiPacket.Sum0
import PoissonMaster.MultiPacket.Sum1
import PoissonMaster.MultiPacket.Sum2
import PoissonMaster.MultiPacket.Sum3
import PoissonMaster.MultiPacket.Sum4
import PoissonMaster.MultiPacket.Sum5
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiPacket.Mixed
theorem partition : mat0 ++ mat1 ++ mat2 ++ mat3 ++ mat4 ++ mat5 = material ∧
    inp0 ++ inp1 ++ inp2 ++ inp3 ++ inp4 ++ inp5 = inputs ∧
    G0 + G1 + G2 + G3 + G4 + G5 = G ∧ B0 + B1 + B2 + B3 + B4 + B5 = B := by decide +kernel
end PoissonMaster.MultiPacket.Mixed
