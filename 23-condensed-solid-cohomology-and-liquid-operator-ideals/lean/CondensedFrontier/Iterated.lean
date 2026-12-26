import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.Preserves.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
namespace CondensedFrontier.Iterated
variable {J C : Type*} [Category* J] [Category* C] (B : C ⥤ C ⥤ C)
  {F : J ⥤ C} (c : Cocone F)

abbrev rows (F : J ⥤ C) := F ⋙ B ⋙ (whiskeringLeft J C C).obj F

def inner : DiagramOfCocones (rows B F) where
  obj i := (B.obj (F.obj i)).mapCocone c
  map f :=
    { hom := (B.map (F.map f)).app c.pt
      w := fun j => (B.map (F.map f)).naturality (c.ι.app j) }
  id i := by
    change (B.map (F.map (𝟙 i))).app c.pt = _
    rw [F.map_id,B.map_id,NatTrans.id_app]
    rfl
  comp f g := by
    change (B.map (F.map (f ≫ g))).app c.pt = _
    rw [F.map_comp,B.map_comp,NatTrans.comp_app]

def pair : Cocone (uncurry.obj (rows B F)) where
  pt := (B.obj c.pt).obj c.pt
  ι :=
    { app := fun i => (B.map (c.ι.app i.1)).app (F.obj i.2) ≫ (B.obj c.pt).map (c.ι.app i.2)
      naturality := by
        intro i j f
        rw [uncurry_obj_map]
        change ((B.map (F.map f.1)).app (F.obj i.2) ≫ (B.obj (F.obj j.1)).map (F.map f.2)) ≫
          (B.map (c.ι.app j.1)).app (F.obj j.2) ≫ (B.obj c.pt).map (c.ι.app j.2) =
          (_ ≫ _) ≫ 𝟙 _
        rw [Category.comp_id,Category.assoc,← Category.assoc _ ((B.map _).app _),
          NatTrans.naturality,Category.assoc]
        erw [← Functor.map_comp,c.w,
          ← Category.assoc,← NatTrans.comp_app,← B.map_comp,c.w]
        rfl }
def joint (hc : IsColimit c)
    (hi : ∀ i, PreservesColimit F (B.obj (F.obj i)))
    (ho : PreservesColimit F (B.flip.obj c.pt)) :
    IsColimit (pair B c) := by
  let Q (j : J) : IsColimit ((inner B c).obj j) :=
    isColimitOfPreserves (B.obj (F.obj j)) hc
  let R : Cocone (inner B c).coconePoints := (B.flip.obj c.pt).mapCocone c
  have hR : IsColimit R := isColimitOfPreserves (B.flip.obj c.pt) hc
  apply IsColimit.ofCoconeUncurry Q
  apply IsColimit.ofIsoColimit hR
  refine Cocone.ext (Iso.refl _) ?_
  intro j
  erw [Iso.refl_hom,Category.comp_id]
  apply (Q j).hom_ext
  intro k
  erw [coconeOfCoconeUncurry_ι_app,IsColimit.fac]
  exact (B.map (c.ι.app j)).naturality (c.ι.app k)

end CondensedFrontier.Iterated
