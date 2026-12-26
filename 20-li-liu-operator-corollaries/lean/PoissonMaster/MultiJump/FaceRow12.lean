import PoissonMaster.MultiJump.FaceData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Faces
open PoissonMaster.MultiJump.Events PoissonMaster.MultiJump.Logarithms

theorem block12 : ((rows.drop 60).take 5).all enclosed = true := by decide +kernel
end PoissonMaster.MultiJump.Faces
