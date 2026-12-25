import CondensedAnalytic.LiquidTheory.Telescope
import Mathlib.CategoryTheory.Triangulated.Functor

/-! A two-sided division of every transition in a telescope induces
an inverse on its cone. The possible error of a triangle filler is
absorbed by the square-zero lemma. -/
noncomputable section
open CategoryTheory Limits Pretriangulated

namespace CondensedAnalytic.LiquidTheory.Telescope
variable {C : Type*} [Category* C] [HasCoproductsOfShape ℕ C]
  {D : Type*} [Category* D] [HasCoproductsOfShape ℕ D]
  {G : C ⥤ D} [PreservesColimitsOfShape (Discrete ℕ) G]
  {X : ℕ → C} (f : ∀ i, X i ⟶ X (i+1))
  (v : ∀ i, G.obj (X i) ⟶ G.obj (X (i+1)))

def liftStep : G.obj (∐ X) ⟶ G.obj (∐ X) :=
  inv (sigmaComparison G X) ≫ Sigma.desc (fun i => v i ≫ G.map (Sigma.ι X (i+1)))

lemma liftStep_eq (i : ℕ) :
    G.map (Sigma.ι X i) ≫ liftStep v = v i ≫ G.map (Sigma.ι X (i+1)) := by
  rw [liftStep, map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_comp_desc]

variable (t : G ⟶ G)
  (hv : ∀ i, v i ≫ t.app (X (i+1)) = G.map (f i))
  (hw : ∀ i, t.app (X i) ≫ v i = G.map (f i))

include hv in
lemma liftStep_left : liftStep v ≫ t.app (∐ X) = G.map (jump f) := by
  apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit G X)
  intro i
  change G.map (Sigma.ι X i) ≫ _ = G.map (Sigma.ι X i) ≫ _
  rw [← Category.assoc, liftStep_eq, Category.assoc, t.naturality, ← Category.assoc,
    hv, ← G.map_comp, ← G.map_comp, incl_jump]

include hw in
lemma liftStep_right : t.app (∐ X) ≫ liftStep v = G.map (jump f) := by
  apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit G X)
  intro i
  change G.map (Sigma.ι X i) ≫ _ = G.map (Sigma.ι X i) ≫ _
  rw [← Category.assoc, t.naturality, Category.assoc, liftStep_eq, ← Category.assoc,
    hw, ← G.map_comp, ← G.map_comp, incl_jump]

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [G.Additive] [G.CommShift ℤ] [G.IsTriangulated] [NatTrans.CommShift t ℤ]

include hv hw in
theorem invert {Z : C} {g : (∐ X) ⟶ Z} {d : Z ⟶ (∐ X)⟦(1 : ℤ)⟧}
    (ht : Triangle.mk (boundary f) g d ∈ distTriang _) : IsIso (t.app Z) := by
  have ht' := G.map_distinguished _ ht
  let h := G.map d ≫ (G.commShiftIso (1 : ℤ)).hom.app (∐ X)
  have he : h ≫ (t.app (∐ X))⟦(1 : ℤ)⟧' = t.app Z ≫ h := by
    unfold h
    rw [Category.assoc, t.shift_app_comm, ← t.naturality_assoc]
  have e : 𝟙 (G.obj (∐ X)) - G.map (boundary f) = G.map (jump f) := by
    rw [boundary, G.map_sub, G.map_id, sub_sub_cancel]
  exact cone_inverse (f := G.map (boundary f)) (g := G.map g) (h := h)
    ht' (t.naturality g) he ((liftStep_right f v t hw).trans e.symm)
    ((liftStep_left f v t hv).trans e.symm)

end CondensedAnalytic.LiquidTheory.Telescope
