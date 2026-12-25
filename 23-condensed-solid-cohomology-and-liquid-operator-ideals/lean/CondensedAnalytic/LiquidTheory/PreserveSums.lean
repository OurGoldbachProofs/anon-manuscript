import CondensedAnalytic.LiquidTheory.DerivedSums
import Mathlib.CategoryTheory.Limits.Constructions.Filtered

/-! Two ways to preserve coproducts: finite sums and the filtered diagram
of finite subsets, or descent along an essentially surjective functor. -/
noncomputable section
open CategoryTheory Limits CoproductsFromFiniteFiltered
namespace CondensedAnalytic.LiquidTheory.Roofs

section
variable {C D : Type*} [Category* C] [Category* D]
  [HasFiniteCoproducts C] [HasFiniteCoproducts D]
  (G : C ⥤ D) [PreservesFiniteCoproducts G] {I : Type} (X : I → C)

abbrev pieces (s : Finset (Discrete I)) (i : s) := X i.val.as

def finiteComparison :
    liftToFinsetObj (Discrete.functor (fun i => G.obj (X i))) ≅
      liftToFinsetObj (Discrete.functor X) ⋙ G :=
  NatIso.ofComponents (fun s => (PreservesCoproduct.iso G (pieces X s)).symm) (by
    intro s t h
    apply Sigma.hom_ext
    intro i
    change Sigma.ι (fun i : s => G.obj (pieces X s i)) i ≫
      (liftToFinsetObj (Discrete.functor fun i => G.obj (X i))).map h ≫ sigmaComparison G (pieces X t) =
      Sigma.ι _ i ≫ sigmaComparison G (pieces X s) ≫ G.map ((liftToFinsetObj (Discrete.functor X)).map h)
    erw [ι_comp_sigmaComparison_assoc, ← G.map_comp, liftToFinsetObj_map,
      liftToFinsetObj_map, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    rfl)

variable [HasCoproduct X] [HasCoproduct (fun i => G.obj (X i))]
  [HasColimitsOfShape (Finset (Discrete I)) C] [HasColimitsOfShape (Finset (Discrete I)) D]
  [PreservesColimitsOfShape (Finset (Discrete I)) G]

theorem finite_to_full :
    IsIso (sigmaComparison G X) := by
  let P := isColimitFiniteSubproductsCocone (fun i => G.obj (X i))
  let Q := isColimitOfPreserves G (isColimitFiniteSubproductsCocone X)
  let e := P.coconePointsIsoOfNatIso Q (finiteComparison G X)
  have he : sigmaComparison G X = e.hom := by
    apply P.hom_ext
    intro s
    have h := P.ι_map (G.mapCocone (finiteSubcoproductsCocone X))
      (finiteComparison G X).hom s
    change (finiteSubcoproductsCocone (fun i => G.obj (X i))).ι.app s ≫ sigmaComparison G X =
      (finiteSubcoproductsCocone (fun i => G.obj (X i))).ι.app s ≫
      P.map (G.mapCocone (finiteSubcoproductsCocone X)) (finiteComparison G X).hom
    rw [h, finiteSubcoproductsCocone_ι_app, Functor.mapCocone_ι_app,
      finiteSubcoproductsCocone_ι_app]
    apply Sigma.hom_ext
    intro i
    change _ ≫ _ ≫ sigmaComparison G X =
      Sigma.ι (fun i : s => G.obj (pieces X s i)) i ≫ sigmaComparison G (pieces X s) ≫ _
    erw [Sigma.ι_comp_desc_assoc, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
      ← G.map_comp, Sigma.ι_comp_desc]
    rfl
  rw [he]
  exact inferInstanceAs (IsIso e.hom)

end

theorem preserve_discrete {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (L : A ⥤ B) [L.EssSurj] (G : B ⥤ D) (I : Type*)
    [HasColimitsOfShape (Discrete I) A] [PreservesColimitsOfShape (Discrete I) L]
    [PreservesColimitsOfShape (Discrete I) (L ⋙ G)] :
    PreservesColimitsOfShape (Discrete I) G where
  preservesColimit {F} := by
    let X := Discrete.functor fun i : I => L.objPreimage (F.obj ⟨i⟩)
    let e : X ⋙ L ≅ F := Discrete.natIso fun i => L.objObjPreimageIso (F.obj i)
    have : PreservesColimit (X ⋙ L) G :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit X))
        (isColimitOfPreserves (L ⋙ G) (colimit.isColimit X))
    exact preservesColimit_of_iso_diagram _ e

section
open DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (I : Type*) [HasColimitsOfShape (Discrete I) C] [HasExactColimitsOfShape (Discrete I) C]

theorem H_sums (n : ℤ) :
    PreservesColimitsOfShape (Discrete I) (homologyFunctor C n) := by
  have : PreservesColimitsOfShape (Discrete I) (Q (C := C)) := Q_preserves_sums
  have := cohomology_sums (C := C) (I := I) n
  have : PreservesColimitsOfShape (Discrete I) (Q ⋙ homologyFunctor C n) :=
    preservesColimitsOfShape_of_natIso (homologyFunctorFactors C n).symm
  exact preserve_discrete Q _ _

theorem derived_preserves_sums_between {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    [HasColimitsOfShape (Discrete I) D] [HasExactColimitsOfShape (Discrete I) D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesColimitsOfShape (Discrete I) F] :
    PreservesColimitsOfShape (Discrete I) F.mapDerivedCategory := by
  have : PreservesColimitsOfShape (Discrete I) (Q (C := C)) := Q_preserves_sums
  have : PreservesColimitsOfShape (Discrete I) (Q (C := D)) := Q_preserves_sums
  have : PreservesColimitsOfShape (Discrete I) (Q ⋙ F.mapDerivedCategory) :=
    preservesColimitsOfShape_of_natIso F.mapDerivedCategoryFactors.symm
  exact preserve_discrete Q _ _

theorem derived_preserves_sums (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesColimitsOfShape (Discrete I) F] :
    PreservesColimitsOfShape (Discrete I) F.mapDerivedCategory :=
  derived_preserves_sums_between I F

end
end CondensedAnalytic.LiquidTheory.Roofs
