import AffineShiftedStrip.ThreeStep.Energy
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

namespace AffineShiftedStrip.ThreeStep.Energy
theorem layer10 : row 10 = 60783370747999709437465892425750119121212085640271905878635 := by decide +kernel
end AffineShiftedStrip.ThreeStep.Energy
