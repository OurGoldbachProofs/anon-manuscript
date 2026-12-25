import CondensedAnalytic.LiquidTheory.Reflection
import Mathlib.CategoryTheory.Localization.Monoidal.Braided

/-! The symmetric monoidal structure obtained by localization, and the
tensor–Hom adjunction in the explicit model L(X ⊗ Y). -/

noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalClosed LiquidNullSequence
open DerivedCondensed.Light

namespace CondensedAnalytic.LiquidTheory

instance monoidal_local : solid.isLocal.IsMonoidal where
  whiskerLeft X _ _ g hg M hM := by
    refine bijective_via ((ihom.adjunction X).homEquiv _ M)
      ((ihom.adjunction X).homEquiv _ M) ?_ (hg _ (isLightSolid_ihom X _ hM))
    exact fun u => curry_natural_left g u
  whiskerRight f hf Y M hM := by
    refine bijective_via braidedCurry braidedCurry ?_ (hf _ (isLightSolid_ihom Y _ hM))
    exact fun u => braidedCurry_pre f u

instance localization : solidify.IsLocalization solid.isLocal := by
  have e : solid = (fun M => M ∈ Set.range solid.ι.obj) := by
    ext M
    exact ⟨fun h => ⟨⟨M,h⟩,rfl⟩, by rintro ⟨N,rfl⟩; exact N.2⟩
  have h := ObjectProperty.isLocalization_isLocal reflection
  exact Eq.mp (congrArg (fun p : ObjectProperty LightCondAb =>
    solidify.IsLocalization p.isLocal) e.symm) h

abbrev SolidMon := LocalizedMonoidal solidify solid.isLocal
  (Iso.refl (solidify.obj (𝟙_ LightCondAb)))

abbrev monoidalReflection : LightCondAb ⥤ SolidMon :=
  Localization.Monoidal.toMonoidalCategory solidify solid.isLocal (Iso.refl _)

theorem symmetric : Nonempty (SymmetricCategory SolidMon) := ⟨inferInstance⟩

theorem strong : Nonempty monoidalReflection.Braided := ⟨inferInstance⟩

def tensorWith (A : LightCondAb) : Solid ⥤ Solid :=
  solid.ι ⋙ tensorLeft A ⋙ solidify

def internal (A : LightCondAb) : Solid ⥤ Solid :=
  solid.lift (solid.ι ⋙ ihom A) (fun M => isLightSolid_ihom A _ M.2)

def tensorHom (A : LightCondAb) (M N : Solid) :
    ((tensorWith A).obj M ⟶ N) ≃ (M ⟶ (internal A).obj N) :=
  (reflection.homEquiv (A ⊗ M.obj) N).trans
    (((ihom.adjunction A).homEquiv M.obj N.obj).trans (solid.fullyFaithfulι.homEquiv (X := M)
      (Y := (internal A).obj N)).symm)

def tensorAdjunction (A : LightCondAb) : tensorWith A ⊣ internal A :=
  Adjunction.mkOfHomEquiv {
    homEquiv := tensorHom A
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      change (reflection.homEquiv _ _).symm (uncurry (f.hom ≫ g.hom)) =
        solidify.map (A ◁ f.hom) ≫ (reflection.homEquiv _ _).symm (uncurry g.hom)
      erw [uncurry_natural_left, Adjunction.homEquiv_naturality_left_symm]
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply solid.ι.map_injective
      change curry (A := A) (reflection.homEquiv (A ⊗ X.obj) Y' (f ≫ g)) =
        curry (A := A) (reflection.homEquiv (A ⊗ X.obj) Y f) ≫ (ihom A).map g.hom
      erw [Adjunction.homEquiv_naturality_right, curry_natural_right]
      rfl
  }

/-- Concrete tensor computation in the localized monoidal structure. -/
def compareTensor (X Y : Solid) :
    (show SolidMon from X) ⊗ (show SolidMon from Y) ≅
      (show SolidMon from solidify.obj (X.obj ⊗ Y.obj)) :=
  let x : monoidalReflection.obj X.obj ≅ (show SolidMon from X) :=
    let t := asIso (reflection.counit.app X); t
  let y : monoidalReflection.obj Y.obj ≅ (show SolidMon from Y) :=
    let t := asIso (reflection.counit.app Y); t
  (x.symm ⊗ᵢ y.symm) ≪≫ Functor.Monoidal.μIso monoidalReflection X.obj Y.obj

theorem tensor_map_eta (M : LightCondAb) : IsIso (solidify.map (unitSequence ▷ M)) :=
  (inverts_iff _).2 (solid.isLocal.whiskerRight_mem _ ((inverts_iff _).mp inverts_eta) M)

def tensorNullIso (M : Solid) : (tensorWith P).obj M ≅ (tensorWith ProdZ).obj M :=
  have := tensor_map_eta M.obj
  let h := asIso (solidify.map (unitSequence ▷ M.obj))
  h

end CondensedAnalytic.LiquidTheory
