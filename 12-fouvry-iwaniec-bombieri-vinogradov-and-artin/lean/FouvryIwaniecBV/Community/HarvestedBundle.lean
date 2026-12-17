import FouvryIwaniecBV.Community.GlueAssembly
import Conjectures.Goldbach.Ms12Type1ShortArcRootSpacingAndD3PellObstruction
import Conjectures.Goldbach.Ms12PrimitiveConicLiftsAndProjectionSecondMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Discharged `CommunityHarvestBundle` for Manuscript 12 (`FouvryIwaniecBV`), instantiating
both statements verbatim from the byte-for-byte harvested proofs in
`lean/Harvested/Conjectures/Goldbach/Ms12*.lean`.
-/

namespace FouvryIwaniecBV.Community

noncomputable section

/-- Discharged bundle combining both community-proved `L-goldbach-ms12-*` theorems. -/
theorem harvestedCommunityBundle : CommunityHarvestBundle :=
  CommunityHarvestBundle.ofTasks
    Conjectures.Goldbach.Ms12Type1ShortArcRootSpacingAndD3PellObstruction
    Conjectures.Goldbach.Ms12PrimitiveConicLiftsAndProjectionSecondMoment

end
end FouvryIwaniecBV.Community
