import Poisson.FifthFaces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
noncomputable section
namespace Poisson.Events.Fifth

theorem block2 : region 2 = true := by decide +kernel
#print axioms block2
end Poisson.Events.Fifth
