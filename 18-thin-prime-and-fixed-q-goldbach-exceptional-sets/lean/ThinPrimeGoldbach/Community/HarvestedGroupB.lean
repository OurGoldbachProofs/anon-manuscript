import ThinPrimeGoldbach.Community.GlueAssembly
import Conjectures.Goldbach.Ms18DoubleSieveSlotDualityAndFourPointSeparation
import Conjectures.Goldbach.Ms18FqFareyBallPartitionHankelRankAndChar2Poisson

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Discharged collision-free Group B bundle (`Tasks 03, 07`) instantiated verbatim from
the byte-for-byte harvested proofs in `lean/Harvested/Conjectures/Goldbach/`.
-/

namespace ThinPrimeGoldbach.Community

noncomputable section

/-- Discharged Group B bundle covering Tasks 03 and 07 (7 files including 5 submodules). -/
theorem harvestedGroupBBundle : GroupBBundle :=
  ⟨Conjectures.Goldbach.Ms18DoubleSieveSlotDualityAndFourPointSeparation,
   Conjectures.Goldbach.Ms18FqFareyBallPartitionHankelRankAndChar2Poisson⟩

end
end ThinPrimeGoldbach.Community
