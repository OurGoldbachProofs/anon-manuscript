import Poisson.ThirdFaces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
noncomputable section
namespace Poisson.Events.Third

theorem block4 : region 4 = true := by decide +kernel
#print axioms block4
end Poisson.Events.Third
