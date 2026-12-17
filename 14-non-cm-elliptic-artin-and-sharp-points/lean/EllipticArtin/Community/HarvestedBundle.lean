import EllipticArtin.Community.GlueAssembly
import Conjectures.Erdos.Ms14Gl2BruhatMackeyAndLittlewoodCost
import Conjectures.Erdos.Ms14FourShiftTentFourierAndGeneralFejerOptimum
import Conjectures.Erdos.Ms14MellinEnergyTailAndGaussLaguerreError
import Conjectures.Erdos.Ms14HallSubgroupMobiusFormulaAndAbsSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Discharged `CommunityHarvestBundle` for Manuscript 14 (`EllipticArtin`), instantiating
all 4 statements verbatim from the byte-for-byte harvested proofs in
`lean/Harvested/Conjectures/Erdos/Ms14*.lean`.
-/

namespace EllipticArtin.Community

noncomputable section

/-- Discharged bundle combining all 4 community-proved `L-erdos-ms14-*` theorems. -/
theorem harvestedCommunityBundle : CommunityHarvestBundle :=
  CommunityHarvestBundle.ofTasks
    Conjectures.Erdos.Ms14Gl2BruhatMackeyAndLittlewoodCost
    Conjectures.Erdos.Ms14FourShiftTentFourierAndGeneralFejerOptimum
    Conjectures.Erdos.Ms14MellinEnergyTailAndGaussLaguerreError
    Conjectures.Erdos.Ms14HallSubgroupMobiusFormulaAndAbsSum

end
end EllipticArtin.Community
