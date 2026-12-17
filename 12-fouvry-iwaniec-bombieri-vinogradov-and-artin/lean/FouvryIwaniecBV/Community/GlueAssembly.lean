import FouvryIwaniecBV.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Typed community harvest bundle for Manuscript 12 (`FouvryIwaniecBV`), assembling
both standalone pure-Mathlib arithmetic core theorems (`L-goldbach-ms12-*`).
-/

namespace FouvryIwaniecBV.Community

noncomputable section

/-- Typed bundle of both standalone pure-Mathlib community theorems for Manuscript 12. -/
structure CommunityHarvestBundle : Prop where
  h01 : Task01Stmt
  h02 : Task02Stmt

/-- Direct 2-argument constructor assembling `CommunityHarvestBundle`. -/
theorem CommunityHarvestBundle.ofTasks
    (t01 : Task01Stmt)
    (t02 : Task02Stmt) :
    CommunityHarvestBundle :=
  ⟨t01, t02⟩

end
end FouvryIwaniecBV.Community
