import AffineShiftedStrip.ThreeStep.Energy
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

namespace AffineShiftedStrip.ThreeStep.Energy
theorem layer5 : row 5 = 61031635023539056296554655137565488265500957469219604853355 := by decide +kernel
end AffineShiftedStrip.ThreeStep.Energy
