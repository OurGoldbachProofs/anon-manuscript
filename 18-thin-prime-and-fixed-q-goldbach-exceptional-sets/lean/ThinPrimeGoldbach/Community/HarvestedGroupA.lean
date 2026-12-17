import ThinPrimeGoldbach.Community.GlueAssembly
import Conjectures.Goldbach.Ms18ModpBohrLiftRankAndConvexLatticePacking
import Conjectures.Goldbach.Ms18RuelleDoublingTransferAndBinaryWeightEnergy
import Conjectures.Goldbach.Ms18FlatModelParsevalBarrierAndChar23Proxies
import Conjectures.Goldbach.Ms18Composite3dPoissonAndKloostermanCorrelation
import Conjectures.Goldbach.Ms18BoseChowlaBhEnergyAndAffineEquidistribution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Discharged collision-free Group A bundle (`Tasks 01, 02, 04, 05, 06`) instantiated
verbatim from the byte-for-byte harvested proofs in `lean/Harvested/Conjectures/Goldbach/`.
-/

namespace ThinPrimeGoldbach.Community

noncomputable section

/-- Discharged Group A bundle covering 5 of the 7 Manuscript 18 community theorems. -/
theorem harvestedGroupABundle : GroupABundle :=
  ⟨Conjectures.Goldbach.Ms18ModpBohrLiftRankAndConvexLatticePacking,
   Conjectures.Goldbach.Ms18RuelleDoublingTransferAndBinaryWeightEnergy,
   Conjectures.Goldbach.Ms18FlatModelParsevalBarrierAndChar23Proxies,
   Conjectures.Goldbach.Ms18Composite3dPoissonAndKloostermanCorrelation,
   Conjectures.Goldbach.Ms18BoseChowlaBhEnergyAndAffineEquidistribution⟩

end
end ThinPrimeGoldbach.Community
