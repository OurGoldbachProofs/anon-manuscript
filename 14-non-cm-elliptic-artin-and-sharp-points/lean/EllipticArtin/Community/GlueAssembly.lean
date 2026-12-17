import EllipticArtin.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Typed community harvest bundle for Manuscript 14 (`EllipticArtin`), assembling the
4 standalone pure-Mathlib core theorems (`L-erdos-ms14-*`).
-/

namespace EllipticArtin.Community

noncomputable section

/-- Typed bundle of all 4 standalone pure-Mathlib community theorems for Manuscript 14. -/
structure CommunityHarvestBundle : Prop where
  h01 : Task01Stmt
  h02 : Task02Stmt
  h03 : Task03Stmt
  h04 : Task04Stmt

/-- Direct 4-argument constructor assembling `CommunityHarvestBundle`. -/
theorem CommunityHarvestBundle.ofTasks
    (t01 : Task01Stmt)
    (t02 : Task02Stmt)
    (t03 : Task03Stmt)
    (t04 : Task04Stmt) :
    CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04⟩

end
end EllipticArtin.Community
