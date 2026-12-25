import CondensedAnalytic.LiquidTheory.Eta
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Sites.Coherent.SheafComparison
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Algebra.Category.ModuleCat.AB

/-! Finite descent and filtered colimits. This is also applicable to
non-extremally disconnected compact spaces. -/
noncomputable section

open CategoryTheory Limits Opposite GrothendieckTopology MonoidalCategory
open LiquidNullSequence DerivedCondensed.Examples DerivedCondensed.Light

namespace CondensedAnalytic.LiquidTheory

section
variable {A C J : Type*} [Category* A] [Category* C] [Category* J]
  [Preregular C] [FinitaryExtensive C] [HasPullbacks C]

theorem isSheaf_flip (G : J ⥤ Sheaf (coherentTopology C) A) :
    Presheaf.IsSheaf (coherentTopology C) (G ⋙ sheafToPresheaf _ A).flip := by
  rw [Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition]
  constructor
  · exact ⟨fun _ => preservesLimitsOfShape_of_evaluation _ _ fun j =>
      inferInstanceAs (PreservesLimitsOfShape _ (G.obj j).obj)⟩
  · intro X B π hπ c hc
    refine ⟨evaluationJointlyReflectsLimits _ (fun j => ?_)⟩
    refine (isLimitMapConeForkEquiv _ _).symm ?_
    exact ((Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition
      (G.obj j).obj).mp (G.obj j).property).2 π c hc |>.some

theorem coherent_pointwise [HasColimitsOfShape J A]
    [PreservesFiniteLimits (colim (J := J) (C := A))] :
    PreservesColimitsOfShape J (sheafToPresheaf (coherentTopology C) A) where
  preservesColimit {G} := by
    suffices CreatesColimit G (sheafToPresheaf (coherentTopology C) A) from inferInstance
    refine Sheaf.createsColimitOfIsSheaf _ (fun c hc => ?_)
    let i : c.pt ≅ (G ⋙ sheafToPresheaf _ _).flip ⋙ colim :=
      hc.coconePointUniqueUpToIso (pointwiseIsColimit _)
    exact (Presheaf.isSheaf_of_iso_iff i).mpr
      (Presheaf.isSheaf_coherent_of_hasPullbacks_comp _ _ (isSheaf_flip G))

end

theorem light_filtered :
    PreservesFilteredColimitsOfSize.{0,0}
      (sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ)) where
  preserves_filtered_colimits _ := coherent_pointwise

abbrev evalSections (S : LightProfinite.{0}) : LightCondAb ⥤ Type :=
  sectionsFunctor ℤ S ⋙ forget (ModuleCat.{0} ℤ)

theorem evalSections_preserves (S : LightProfinite.{0}) :
    PreservesFilteredColimitsOfSize.{0,0} (evalSections S) := by
  have h := light_filtered
  unfold evalSections sectionsFunctor
  infer_instance

theorem free_finitelyPresentable (S : LightProfinite.{0}) :
    IsFinitelyPresentable.{0} (LiquidNullSequence.Free S) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  have := evalSections_preserves S
  refine ⟨fun J _ _ => ⟨fun {G} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  have hd := isColimitOfPreserves (evalSections S) hc
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) (fun j x y hxy => ?_)
  · obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hd (freeSectionEquiv S _ x)
    change (G.obj j).obj.obj (op S) at y
    refine ⟨j, (freeSectionEquiv S _).symm y, (freeSectionEquiv S _).injective ?_⟩
    change freeSectionEquiv S _ x = freeSectionEquiv S _
      ((freeSectionEquiv S _).symm y ≫ c.ι.app j)
    rw [freeSectionEquiv_postcomp, AddEquiv.apply_symm_apply]
    exact hy.symm
  · change x ≫ c.ι.app j = y ≫ c.ι.app j at hxy
    have e := congrArg (freeSectionEquiv S _) hxy
    rw [freeSectionEquiv_postcomp, freeSectionEquiv_postcomp] at e
    obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hd
      (i := j) (freeSectionEquiv S _ x) (freeSectionEquiv S _ y)).mp e
    refine ⟨k, f, (freeSectionEquiv S _).injective ?_⟩
    change freeSectionEquiv S _ (x ≫ G.map f) = freeSectionEquiv S _ (y ≫ G.map f)
    rw [freeSectionEquiv_postcomp, freeSectionEquiv_postcomp]
    exact hf

open Cardinal
attribute [local instance] fact_isRegular_aleph0

theorem probe_finitelyPresentable (S : LightProfinite.{0}) :
    IsFinitelyPresentable.{0} (P ⊗ LiquidNullSequence.Free S) := by
  let r := (nullSeqQuotientModRetract ℤ).map (MonoidalCategory.tensorRight
    (LiquidNullSequence.Free S))
  have h := free_finitelyPresentable (Seq ⊗ S)
  have h' : IsFinitelyPresentable.{0} (freeNullSeqMod ℤ ⊗ LiquidNullSequence.Free S) :=
    @isCardinalPresentable_of_iso _ _ _ _ (freeTensorIso Seq S).symm ℵ₀ _ h
  exact @Retract.isCardinalPresentable _ _ _ _ r ℵ₀ _ h'

end CondensedAnalytic.LiquidTheory
