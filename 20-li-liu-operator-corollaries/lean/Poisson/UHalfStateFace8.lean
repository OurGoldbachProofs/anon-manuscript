import Poisson.UHalfFaces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
noncomputable section
namespace Poisson.Events.UHalf

theorem block8 : region 8 = true := by decide +kernel
#print axioms block8
end Poisson.Events.UHalf
