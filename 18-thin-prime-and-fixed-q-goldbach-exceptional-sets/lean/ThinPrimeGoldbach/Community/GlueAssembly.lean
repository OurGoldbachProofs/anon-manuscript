import ThinPrimeGoldbach.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Typed community harvest bundles for Manuscript 18 (`ThinPrimeGoldbach`).

Because the 12 verbatim harvested `.lean` files preserve exact upstream SHA-256
provenance and contain two disjoint pairs of colliding public auxiliary helper names
(`MS18.dual` / `MS18.lower` across Tasks 02 and 03; root-level `part2` / `part3`
across Tasks 04 and 07), the concrete harvested theorem instantiations are partitioned
into two collision-free import groups:
- `GroupABundle` (`HarvestedGroupA.lean`): Tasks 01, 02, 04, 05, 06 (5 standalone files);
- `GroupBBundle` (`HarvestedGroupB.lean`): Tasks 03 and 07 (7 files including 5 submodules).

Both groups compose cleanly into `CommunityHarvestBundle` at the statement level with
zero namespace collisions.
-/

namespace ThinPrimeGoldbach.Community

noncomputable section

/-- Collision-free Group A bundle (Tasks 01, 02, 04, 05, 06). -/
structure GroupABundle : Prop where
  h01 : Task01Stmt
  h02 : Task02Stmt
  h04 : Task04Stmt
  h05 : Task05Stmt
  h06 : Task06Stmt

/-- Collision-free Group B bundle (Tasks 03, 07). -/
structure GroupBBundle : Prop where
  h03 : Task03Stmt
  h07 : Task07Stmt

/-- Complete typed bundle of all 7 standalone pure-Mathlib community theorems for Manuscript 18. -/
structure CommunityHarvestBundle : Prop where
  h01 : Task01Stmt
  h02 : Task02Stmt
  h03 : Task03Stmt
  h04 : Task04Stmt
  h05 : Task05Stmt
  h06 : Task06Stmt
  h07 : Task07Stmt

/-- Direct 7-argument constructor assembling `CommunityHarvestBundle`. -/
theorem CommunityHarvestBundle.ofTasks
    (t01 : Task01Stmt)
    (t02 : Task02Stmt)
    (t03 : Task03Stmt)
    (t04 : Task04Stmt)
    (t05 : Task05Stmt)
    (t06 : Task06Stmt)
    (t07 : Task07Stmt) :
    CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06, t07⟩

/-- Composition of the two collision-free group bundles into `CommunityHarvestBundle`. -/
theorem CommunityHarvestBundle.ofGroups
    (A : GroupABundle) (B : GroupBBundle) :
    CommunityHarvestBundle :=
  ⟨A.h01, A.h02, B.h03, A.h04, A.h05, A.h06, B.h07⟩

end
end ThinPrimeGoldbach.Community
