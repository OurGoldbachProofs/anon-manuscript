import ThinPrimeGoldbach.Community.GlueAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Top-level verification entry point for Manuscript 18 (`ThinPrimeGoldbach`).

To run `#print axioms` on all 7 verbatim harvested theorems with zero namespace
collisions, check both disjoint verification modules alongside this file:
- `lake env lean lean/ThinPrimeGoldbach/Community/VerifyGroupA.lean`
- `lake env lean lean/ThinPrimeGoldbach/Community/VerifyGroupB.lean`
-/

#print axioms ThinPrimeGoldbach.Community.CommunityHarvestBundle.ofTasks
#print axioms ThinPrimeGoldbach.Community.CommunityHarvestBundle.ofGroups
