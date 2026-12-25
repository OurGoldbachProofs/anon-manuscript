import CondensedAnalytic.LiquidTheory.PreserveSums
import CondensedAnalytic.LiquidTheory.CoherentColimits

/-! Compactness of the internal null-sequence functor, first on the
heart and then on the unbounded derived category. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory Opposite
open LiquidNullSequence DerivedCondensed.Light

namespace CondensedAnalytic.LiquidTheory

theorem post_detected {A B D : Type*} [Category* A] [Category* B] [Category* D]
    {J : Type*} [Category* J] (F : J ⥤ A) (G : A ⥤ B) (H : B ⥤ D)
    [HasColimit F] [HasColimit (F ⋙ G)] [PreservesColimit (F ⋙ G) H]
    [PreservesColimit F (G ⋙ H)] : IsIso (H.map (colimit.post F G)) := by
  let a := isColimitOfPreserves H (colimit.isColimit (F ⋙ G))
  let b := isColimitOfPreserves (G ⋙ H) (colimit.isColimit F)
  let e := a.coconePointUniqueUpToIso b
  have he : H.map (colimit.post F G) = e.hom := by
    apply a.hom_ext
    intro j
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom a b j]
    change H.map (colimit.ι (F ⋙ G) j) ≫ _ = H.map (G.map (colimit.ι F j))
    rw [← H.map_comp, colimit.ι_post]
  rw [he]
  exact inferInstanceAs (IsIso e.hom)

theorem iso_of_free_tests {A B : LightCondAb} (f : A ⟶ B)
    (h : ∀ S : LightProfinite.{0}, IsIso ((coyoneda.obj (op (LiquidNullSequence.Free S))).map f)) :
    IsIso f := by
  rw [← isIso_iff_of_reflects_iso f (sheafToPresheaf _ _)]
  rw [NatTrans.isIso_iff_isIso_app]
  intro S
  rw [ConcreteCategory.isIso_iff_bijective]
  have hg : Function.Bijective (fun g : LiquidNullSequence.Free S.unop ⟶ A => g ≫ f) :=
    (isIso_iff_bijective _).mp (h S.unop)
  refine bijective_via (freeSectionEquiv S.unop A).symm.toEquiv
    (freeSectionEquiv S.unop B).symm.toEquiv ?_ hg
  intro x
  apply (freeSectionEquiv S.unop B).injective
  change freeSectionEquiv S.unop B ((freeSectionEquiv S.unop B).symm _) =
    freeSectionEquiv S.unop B ((freeSectionEquiv S.unop A).symm _ ≫ f)
  rw [freeSectionEquiv_postcomp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

section

local notation "N" => nullSeqQuotientMod ℤ

theorem null_filtered (J : Type) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (ihom N) where
  preservesColimit {F} := by
    have : HasColimitsOfSize.{0,0} LightCondAb := IsGrothendieckAbelian.hasColimits _
    have : IsIso (colimit.post F (ihom N)) := by
      apply iso_of_free_tests
      intro S
      let Y := coyoneda.obj (op (LiquidNullSequence.Free S))
      have h₁ := free_finitelyPresentable S
      have h₂ : IsFinitelyPresentable.{0} ((tensorLeft N).obj (LiquidNullSequence.Free S)) :=
        probe_finitelyPresentable S
      have h₃ : PreservesColimitsOfShape J (ihom N ⋙ Y) := by
        let e : coyoneda.obj (op ((tensorLeft N).obj (LiquidNullSequence.Free S))) ≅
            ihom N ⋙ Y := (ihom.adjunction N).compCoyonedaIso.app (op (LiquidNullSequence.Free S))
        exact preservesColimitsOfShape_of_natIso e
      exact post_detected F (ihom N) Y
    exact preservesColimit_of_isIso_post _ _

theorem null_sums (I : Type) : PreservesColimitsOfShape (Discrete I) (ihom N) := by
  have hc : HasColimitsOfShape (Discrete I) LightCondAb :=
    (IsGrothendieckAbelian.hasColimits.{0} LightCondAb).has_colimits_of_shape _
  have := null_filtered (Finset (Discrete I))
  have h : ∀ X : I → LightCondAb, PreservesColimit (Discrete.functor X) (ihom N) := by
    intro X
    have := Roofs.finite_to_full (ihom N) X
    exact PreservesCoproduct.of_iso_comparison _ _
  exact preservesColimitsOfShape_of_discrete _

variable [HasDerivedCategory LightCondAb]

theorem derived_null_sums (I : Type) :
    PreservesColimitsOfShape (Discrete I) (derivedInternalHom N) := by
  have hc : HasColimitsOfShape (Discrete I) LightCondAb :=
    (IsGrothendieckAbelian.hasColimits.{0} LightCondAb).has_colimits_of_shape _
  have : HasExactColimitsOfShape (Discrete I) LightCondAb :=
    (IsGrothendieckAbelian.ab4OfSize.{0} LightCondAb).ofShape I
  have := null_sums I
  exact Roofs.derived_preserves_sums I (ihom N)

theorem light_derived_sums (I : Type) :
    HasColimitsOfShape (Discrete I) (DerivedCategory LightCondAb) := by
  have hc : HasColimitsOfShape (Discrete I) LightCondAb :=
    (IsGrothendieckAbelian.hasColimits.{0} LightCondAb).has_colimits_of_shape _
  have : HasExactColimitsOfShape (Discrete I) LightCondAb :=
    (IsGrothendieckAbelian.ab4OfSize.{0} LightCondAb).ofShape I
  exact Roofs.derived_sums

end
end CondensedAnalytic.LiquidTheory
