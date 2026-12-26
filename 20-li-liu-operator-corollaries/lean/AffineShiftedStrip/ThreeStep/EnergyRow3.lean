import AffineShiftedStrip.ThreeStep.Energy
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

namespace AffineShiftedStrip.ThreeStep.Energy
theorem layer3 : row 3 = 61031635026313625811175041146342796190110776014347664290411 := by decide +kernel
end AffineShiftedStrip.ThreeStep.Energy
