import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

/-!
# General Layer-2 Derived Category Infrastructure (`DerivedCondensed.Basic.DerivedAdjunction`)

Provides reusable derived-category theorems for exact functors between abelian categories,
serving as the homological backbone of Layer-2 Derived Condensed Mathematics:

1. `mapDerivedCategoryHomologyIso`: any exact functor `F : C₁ ⥤ C₂` commutes with
   `DerivedCategory.homologyFunctor` up to canonical natural isomorphism
   `F.mapDerivedCategory ⋙ homologyFunctor C₂ n ≅ homologyFunctor C₁ n ⋙ F`.
2. `isIso_mapDerivedCategory_app_iff_homology`: for any natural transformation `τ : F ⟶ G`
   between exact functors and ANY object `K : DerivedCategory C₁` (including unbounded complexes!),
   `IsIso (τ.mapDerivedCategory.app K) ↔ ∀ n : ℤ, IsIso (τ.app (H^n(K)))`.
3. `mapDerivedCategoryAdjunction`: any adjunction `adj : L ⊣ R` between exact functors lifts to
   a triangulated adjunction `L.mapDerivedCategory ⊣ R.mapDerivedCategory` on unbounded derived
   categories.
4. `isIsoNatTransProperty_isTriangulated`: for any shift-compatible natural transformation
   `τ : F ⟶ G` between triangulated functors, `{ K | IsIso (τ.app K) }` is a triangulated
   subcategory closed under isomorphisms, shifts, and 2-out-of-3 on distinguished triangles.
5. `isIsoNatTransProperty_hasInducedTStructure`: when `τ : F ⟶ G` comes from exact functors on
   abelian categories, `{ K | IsIso (τ.mapDerivedCategory.app K) }` admits an induced
   t-structure (`ObjectProperty.HasInducedTStructure DerivedCategory.TStructure.t`)!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DerivedCondensed

open CategoryTheory Limits Pretriangulated Triangulated Localization ZeroObject

/-- Helper: an additive functor preserves `IsZero` objects. -/
lemma isZero_map_of_preservesZeroMorphisms {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] (F : C₁ ⥤ C₂) [F.PreservesZeroMorphisms]
    {X : C₁} (hX : IsZero X) : IsZero (F.obj X) :=
  (IsZero.iff_id_eq_zero _).2 (by
    rw [← F.map_id, hX.eq_of_src (𝟙 X) 0, F.map_zero])

section ExactFunctorHomology

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂]

/-- Exact functor `F` commutes with `HomologicalComplex.homologyFunctor` at degree `n : ℤ`. -/
noncomputable def mapHomologicalComplexHomologyIso
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor C₂ (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor C₁ (ComplexShape.up ℤ) n ⋙ F :=
  NatIso.ofComponents
    (fun K => (K.sc n).mapHomologyIso F)
    (fun f => ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C₁ (.up ℤ) n).map f) F)

/-- Exact functor `F` commutes with `DerivedCategory.homologyFunctor` at degree `n : ℤ`. -/
noncomputable def mapDerivedCategoryHomologyIso
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n ≅
      DerivedCategory.homologyFunctor C₁ n ⋙ F := by
  letI : Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) n)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors C₂ n)⟩
  letI : Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (HomologicalComplex.homologyFunctor C₁ (.up ℤ) n ⋙ F)
      (DerivedCategory.homologyFunctor C₁ n ⋙ F) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C₁ n) F⟩
  exact liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) n)
    (HomologicalComplex.homologyFunctor C₁ (.up ℤ) n ⋙ F)
    (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n)
    (DerivedCategory.homologyFunctor C₁ n ⋙ F)
    (mapHomologicalComplexHomologyIso F n)

lemma mapDerivedCategoryHomologyIso_hom_app_Q_obj
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) (K : CochainComplex C₁ ℤ) :
    (mapDerivedCategoryHomologyIso F n).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app K) ≫
        (DerivedCategory.homologyFunctorFactors C₂ n).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        ((K.sc n).mapHomologyIso F).hom ≫
        F.map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app K) := by
  let _ : Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) n)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors C₂ n)⟩
  let _ : Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (HomologicalComplex.homologyFunctor C₁ (.up ℤ) n ⋙ F)
      (DerivedCategory.homologyFunctor C₁ n ⋙ F) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C₁ n) F⟩
  dsimp only [mapDerivedCategoryHomologyIso]
  rw [liftNatIso_hom, liftNatTrans_app]
  simp [Lifting.iso, mapHomologicalComplexHomologyIso]
  rfl

/-- Naturality of `mapDerivedCategoryHomologyIso` with respect to any natural transformation
`τ : F ⟶ G` between exact functors. -/
lemma mapDerivedCategory_homology_naturality
    {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (n : ℤ) (K : DerivedCategory C₁) :
    (DerivedCategory.homologyFunctor C₂ n).map (τ.mapDerivedCategory.app K) ≫
      (mapDerivedCategoryHomologyIso G n).hom.app K =
    (mapDerivedCategoryHomologyIso F n).hom.app K ≫
      τ.app ((DerivedCategory.homologyFunctor C₁ n).obj K) := by
  have hNat : Functor.whiskerRight τ.mapDerivedCategory (DerivedCategory.homologyFunctor C₂ n) ≫
      (mapDerivedCategoryHomologyIso G n).hom =
      (mapDerivedCategoryHomologyIso F n).hom ≫
        Functor.whiskerLeft (DerivedCategory.homologyFunctor C₁ n) τ := by
    apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    intro X
    dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [NatTrans.mapDerivedCategory_app_Q_obj, Functor.map_comp, Functor.map_comp,
      mapDerivedCategoryHomologyIso_hom_app_Q_obj G n X,
      mapDerivedCategoryHomologyIso_hom_app_Q_obj F n X]
    simp only [Category.assoc]
    have hcancel : (DerivedCategory.homologyFunctor C₂ n).map
          (G.mapDerivedCategoryFactors.inv.app X) ≫
        (DerivedCategory.homologyFunctor C₂ n).map (G.mapDerivedCategoryFactors.hom.app X) =
        𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    rw [reassoc_of% hcancel]
    have hhf := DerivedCategory.homologyFunctorFactors_hom_naturality
      ((τ.mapHomologicalComplex (.up ℤ)).app X) n
    rw [reassoc_of% hhf]
    have hsc : HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app X) n ≫
        ((X.sc n).mapHomologyIso G).hom =
        ((X.sc n).mapHomologyIso F).hom ≫ τ.app (X.homology n) := by
      change ShortComplex.homologyMap ((X.sc n).mapNatTrans τ) ≫ ((X.sc n).mapHomologyIso G).hom = _
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      rfl
    rw [reassoc_of% hsc]
    have hnat := τ.naturality ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app X)
    dsimp only [Functor.comp_obj, HomologicalComplex.homologyFunctor_obj] at hnat
    rw [hnat]
  exact congrArg (fun α : F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n ⟶
      DerivedCategory.homologyFunctor C₁ n ⋙ G => α.app K) hNat

/-- **Cohomological Conservativity Criterion for Derived Natural Transformations**:
for any natural transformation `τ : F ⟶ G` between exact functors and ANY (even unbounded)
object `K : DerivedCategory C₁`, `τ.mapDerivedCategory.app K` is an isomorphism in
`DerivedCategory C₂` iff `τ.app (H^n(K))` is an isomorphism in `C₂` for every `n : ℤ`! -/
theorem isIso_mapDerivedCategory_app_iff_homology
    {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (K : DerivedCategory C₁) :
    IsIso (τ.mapDerivedCategory.app K) ↔
      ∀ n : ℤ, IsIso (τ.app ((DerivedCategory.homologyFunctor C₁ n).obj K)) := by
  rw [DerivedCategory.isIso_iff]
  refine forall_congr' fun n => ?_
  have h := mapDerivedCategory_homology_naturality τ n K
  constructor
  · intro _
    have hEq : τ.app ((DerivedCategory.homologyFunctor C₁ n).obj K) =
        (mapDerivedCategoryHomologyIso F n).inv.app K ≫
          (DerivedCategory.homologyFunctor C₂ n).map (τ.mapDerivedCategory.app K) ≫
          (mapDerivedCategoryHomologyIso G n).hom.app K := by
      rw [h, Iso.inv_hom_id_app_assoc]
    rw [hEq]
    infer_instance
  · intro _
    have hEq : (DerivedCategory.homologyFunctor C₂ n).map (τ.mapDerivedCategory.app K) =
        (mapDerivedCategoryHomologyIso F n).hom.app K ≫
          τ.app ((DerivedCategory.homologyFunctor C₁ n).obj K) ≫
          (mapDerivedCategoryHomologyIso G n).inv.app K := by
      rw [← reassoc_of% h, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    rw [hEq]
    infer_instance

end ExactFunctorHomology

section DerivedAdjunction

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂]

/-- Lift an adjunction `adj : L ⊣ R` between additive functors to an adjunction on cochain complexes. -/
noncomputable def mapCochainComplexAdjunction
    {L : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} [L.Additive] [R.Additive] (adj : L ⊣ R) :
    L.mapHomologicalComplex (ComplexShape.up ℤ) ⊣ R.mapHomologicalComplex (ComplexShape.up ℤ) :=
  Adjunction.mkOfUnitCounit
    { unit := (Functor.mapHomologicalComplexIdIso C₁ (.up ℤ)).inv ≫
        NatTrans.mapHomologicalComplex adj.unit (.up ℤ) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (L ⋙ R)) (.up ℤ)).inv
      counit := (Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ L)) (.up ℤ)).hom ≫
        NatTrans.mapHomologicalComplex adj.counit (.up ℤ) ≫
        (Functor.mapHomologicalComplexIdIso C₂ (.up ℤ)).hom
      left_triangle := by
        ext K n
        simp [adj.left_triangle_components (K.X n)]
      right_triangle := by
        ext K n
        simp [adj.right_triangle_components (K.X n)] }

/-- **Derived Adjunction for Exact Functors**:
any adjunction `adj : L ⊣ R` between exact functors between abelian categories lifts to an
adjunction `L.mapDerivedCategory ⊣ R.mapDerivedCategory` on full unbounded derived categories! -/
noncomputable def mapDerivedCategoryAdjunction
    {L : C₁ ⥤ C₂} {R : C₂ ⥤ C₁}
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (adj : L ⊣ R) :
    L.mapDerivedCategory ⊣ R.mapDerivedCategory := by
  letI : CatCommSq (L.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
      L.mapDerivedCategory := ⟨L.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (R.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
      R.mapDerivedCategory := ⟨R.mapDerivedCategoryFactors.symm⟩
  exact (mapCochainComplexAdjunction adj).localization
    DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso C₂ (.up ℤ))
    L.mapDerivedCategory R.mapDerivedCategory

/-- Unit-level mate identity on `DerivedCategory`: if `α : L₁ ⟶ L₂` and `β : R₂ ⟶ R₁` are
conjugate under `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` between exact functors, then their
lifted natural transformations on `DerivedCategory` satisfy the corresponding unit-mate
identity. -/
lemma mapDerivedCategoryAdjunction_mate_unit
    {L₁ L₂ : C₁ ⥤ C₂} {R₁ R₂ : C₂ ⥤ C₁}
    [L₁.Additive] [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
    [L₂.Additive] [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
    [R₁.Additive] [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
    [R₂.Additive] [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : L₁ ⟶ L₂) (β : R₂ ⟶ R₁)
    (hmate : ∀ X : C₁, adj₁.unit.app X ≫ R₁.map (α.app X) =
      adj₂.unit.app X ≫ β.app (L₂.obj X)) :
    (mapDerivedCategoryAdjunction adj₁).unit ≫
        Functor.whiskerRight α.mapDerivedCategory R₁.mapDerivedCategory =
      (mapDerivedCategoryAdjunction adj₂).unit ≫
        Functor.whiskerLeft L₂.mapDerivedCategory β.mapDerivedCategory := by
  let : CatCommSq (L₁.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
      L₁.mapDerivedCategory := ⟨L₁.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (L₂.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
      L₂.mapDerivedCategory := ⟨L₂.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (R₁.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
      R₁.mapDerivedCategory := ⟨R₁.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (R₂.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
      R₂.mapDerivedCategory := ⟨R₂.mapDerivedCategoryFactors.symm⟩
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
  intro K
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    mapDerivedCategoryAdjunction]
  change (Adjunction.Localization.ε (mapCochainComplexAdjunction adj₁)
        DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
        DerivedCategory.Q L₁.mapDerivedCategory R₁.mapDerivedCategory).app
      (DerivedCategory.Q.obj K) ≫
      R₁.mapDerivedCategory.map (α.mapDerivedCategory.app (DerivedCategory.Q.obj K)) =
    (Adjunction.Localization.ε (mapCochainComplexAdjunction adj₂)
        DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
        DerivedCategory.Q L₂.mapDerivedCategory R₂.mapDerivedCategory).app
      (DerivedCategory.Q.obj K) ≫
      β.mapDerivedCategory.app (L₂.mapDerivedCategory.obj (DerivedCategory.Q.obj K))
  rw [Adjunction.Localization.ε_app, Adjunction.Localization.ε_app,
    NatTrans.mapDerivedCategory_app_Q_obj α K]
  change (DerivedCategory.Q.map ((mapCochainComplexAdjunction adj₁).unit.app K) ≫
      R₁.mapDerivedCategoryFactors.inv.app ((L₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
      R₁.mapDerivedCategory.map (L₁.mapDerivedCategoryFactors.inv.app K)) ≫
      R₁.mapDerivedCategory.map (L₁.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app K) ≫
        L₂.mapDerivedCategoryFactors.inv.app K) =
    (DerivedCategory.Q.map ((mapCochainComplexAdjunction adj₂).unit.app K) ≫
      R₂.mapDerivedCategoryFactors.inv.app ((L₂.mapHomologicalComplex (.up ℤ)).obj K) ≫
      R₂.mapDerivedCategory.map (L₂.mapDerivedCategoryFactors.inv.app K)) ≫
      β.mapDerivedCategory.app (L₂.mapDerivedCategory.obj (DerivedCategory.Q.obj K))
  simp only [Category.assoc]
  rw [← R₁.mapDerivedCategory.map_comp, Iso.inv_hom_id_app_assoc,
    R₁.mapDerivedCategory.map_comp]
  have hnatR :
      R₁.mapDerivedCategoryFactors.inv.app ((L₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
          R₁.mapDerivedCategory.map
            (DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app K)) =
        DerivedCategory.Q.map
            ((R₁.mapHomologicalComplex (.up ℤ)).map ((α.mapHomologicalComplex (.up ℤ)).app K)) ≫
          R₁.mapDerivedCategoryFactors.inv.app ((L₂.mapHomologicalComplex (.up ℤ)).obj K) :=
    (R₁.mapDerivedCategoryFactors.inv.naturality ((α.mapHomologicalComplex (.up ℤ)).app K)).symm
  rw [reassoc_of% hnatR, ← DerivedCategory.Q.map_comp_assoc]
  have hβ := β.mapDerivedCategory.naturality (L₂.mapDerivedCategoryFactors.inv.app K)
  have hβ' : R₂.mapDerivedCategory.map (L₂.mapDerivedCategoryFactors.inv.app K) ≫
      β.mapDerivedCategory.app (L₂.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      β.mapDerivedCategory.app (DerivedCategory.Q.obj ((L₂.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      R₁.mapDerivedCategory.map (L₂.mapDerivedCategoryFactors.inv.app K) := hβ
  rw [hβ', NatTrans.mapDerivedCategory_app_Q_obj β ((L₂.mapHomologicalComplex (.up ℤ)).obj K)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← DerivedCategory.Q.map_comp_assoc]
  congr 2
  ext n
  simpa [mapCochainComplexAdjunction] using hmate (K.X n)

/-- Hom-set mate identity on `DerivedCategory`: precomposition with `α.mapDerivedCategory`
corresponds under `mapDerivedCategoryAdjunction` to postcomposition with `β.mapDerivedCategory`. -/
lemma mapDerivedCategoryAdjunction_homEquiv_mate
    {L₁ L₂ : C₁ ⥤ C₂} {R₁ R₂ : C₂ ⥤ C₁}
    [L₁.Additive] [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
    [L₂.Additive] [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
    [R₁.Additive] [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
    [R₂.Additive] [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : L₁ ⟶ L₂) (β : R₂ ⟶ R₁)
    (hmate : ∀ X : C₁, adj₁.unit.app X ≫ R₁.map (α.app X) =
      adj₂.unit.app X ≫ β.app (L₂.obj X))
    (X : DerivedCategory C₁) (Y : DerivedCategory C₂)
    (g : L₂.mapDerivedCategory.obj X ⟶ Y) :
    (mapDerivedCategoryAdjunction adj₁).homEquiv X Y (α.mapDerivedCategory.app X ≫ g) =
      (mapDerivedCategoryAdjunction adj₂).homEquiv X Y g ≫ β.mapDerivedCategory.app Y := by
  have hu := congrArg (fun τ => τ.app X)
    (mapDerivedCategoryAdjunction_mate_unit adj₁ adj₂ α β hmate)
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hu
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    R₁.mapDerivedCategory.map_comp, ← Category.assoc, hu, Category.assoc,
    ← β.mapDerivedCategory.naturality g, Category.assoc]

end DerivedAdjunction

section TruncationHomology

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Canonical `≤ n` truncation `truncLEι n` induces an isomorphism on `H^k` for all `k ≤ n`. -/
lemma isIso_homologyFunctor_map_truncLEι_app
    (K : DerivedCategory C) (n k : ℤ) (hk : k ≤ n) :
    IsIso ((DerivedCategory.homologyFunctor C k).map
      ((DerivedCategory.TStructure.t.truncLEι n).app K)) := by
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished n (n + 1) rfl K
  have hz1 : IsZero ((DerivedCategory.homologyFunctor C (k - 1)).obj
      ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj K)) :=
    DerivedCategory.isZero_of_isGE _ (n + 1) (k - 1) (by omega)
  have hz2 : IsZero ((DerivedCategory.homologyFunctor C k).obj
      ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj K)) :=
    DerivedCategory.isZero_of_isGE _ (n + 1) k (by omega)
  have hmono : Mono ((DerivedCategory.homologyFunctor C k).map
      ((DerivedCategory.TStructure.t.truncLEι n).app K)) :=
    (DerivedCategory.HomologySequence.exact₁ _ hT (k - 1) k (by omega)).mono_g (hz1.eq_of_src _ _)
  have hepi : Epi ((DerivedCategory.homologyFunctor C k).map
      ((DerivedCategory.TStructure.t.truncLEι n).app K)) :=
    (DerivedCategory.HomologySequence.exact₂ _ hT k).epi_f (hz2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Canonical `≥ n` truncation `truncGEπ n` induces an isomorphism on `H^k` for all `n ≤ k`. -/
lemma isIso_homologyFunctor_map_truncGEπ_app
    (K : DerivedCategory C) (n k : ℤ) (hk : n ≤ k) :
    IsIso ((DerivedCategory.homologyFunctor C k).map
      ((DerivedCategory.TStructure.t.truncGEπ n).app K)) := by
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished (n - 1) n (by omega) K
  have hz1 : IsZero ((DerivedCategory.homologyFunctor C k).obj
      ((DerivedCategory.TStructure.t.truncLE (n - 1)).obj K)) :=
    DerivedCategory.isZero_of_isLE _ (n - 1) k (by omega)
  have hz2 : IsZero ((DerivedCategory.homologyFunctor C (k + 1)).obj
      ((DerivedCategory.TStructure.t.truncLE (n - 1)).obj K)) :=
    DerivedCategory.isZero_of_isLE _ (n - 1) (k + 1) (by omega)
  have hmono : Mono ((DerivedCategory.homologyFunctor C k).map
      ((DerivedCategory.TStructure.t.truncGEπ n).app K)) :=
    (DerivedCategory.HomologySequence.exact₂ _ hT k).mono_g (hz1.eq_of_src _ _)
  have hepi : Epi ((DerivedCategory.homologyFunctor C k).map
      ((DerivedCategory.TStructure.t.truncGEπ n).app K)) :=
    (DerivedCategory.HomologySequence.exact₃ _ hT k (k + 1) rfl).epi_f (hz2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end TruncationHomology

section TriangulatedIsoSubcategory

/-- For any shift-compatible natural transformation `τ : F ⟶ G` between triangulated functors,
the object property `{ K | IsIso (τ.app K) }` is a triangulated subcategory! -/
def isIsoNatTransProperty
    {T₁ T₂ : Type*} [Category* T₁] [Category* T₂]
    [HasZeroObject T₁] [HasShift T₁ ℤ] [Preadditive T₁]
    [∀ n : ℤ, (shiftFunctor T₁ n).Additive] [Pretriangulated T₁]
    [HasZeroObject T₂] [HasShift T₂ ℤ] [Preadditive T₂]
    [∀ n : ℤ, (shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    {F G : T₁ ⥤ T₂} [F.CommShift ℤ] [G.CommShift ℤ]
    (τ : F ⟶ G) : ObjectProperty T₁ :=
  fun K => IsIso (τ.app K)

instance isIsoNatTransProperty_closedUnderIsomorphisms
    {T₁ T₂ : Type*} [Category* T₁] [Category* T₂]
    [HasZeroObject T₁] [HasShift T₁ ℤ] [Preadditive T₁]
    [∀ n : ℤ, (shiftFunctor T₁ n).Additive] [Pretriangulated T₁]
    [HasZeroObject T₂] [HasShift T₂ ℤ] [Preadditive T₂]
    [∀ n : ℤ, (shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    {F G : T₁ ⥤ T₂} [F.CommShift ℤ] [G.CommShift ℤ]
    (τ : F ⟶ G) : (isIsoNatTransProperty τ).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have : IsIso (τ.app X) := hX
    have hEq : τ.app Y = F.map e.inv ≫ τ.app X ≫ G.map e.hom := by
      rw [← τ.naturality e.hom, ← CategoryTheory.Functor.map_comp_assoc, e.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    change IsIso (τ.app Y)
    rw [hEq]
    infer_instance

instance isIsoNatTransProperty_containsZero
    {T₁ T₂ : Type*} [Category* T₁] [Category* T₂]
    [HasZeroObject T₁] [HasShift T₁ ℤ] [Preadditive T₁]
    [∀ n : ℤ, (shiftFunctor T₁ n).Additive] [Pretriangulated T₁]
    [HasZeroObject T₂] [HasShift T₂ ℤ] [Preadditive T₂]
    [∀ n : ℤ, (shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    {F G : T₁ ⥤ T₂} [F.CommShift ℤ] [G.CommShift ℤ]
    [F.IsTriangulated] [G.IsTriangulated]
    (τ : F ⟶ G) : (isIsoNatTransProperty τ).ContainsZero where
  exists_zero := ⟨0, isZero_zero T₁,
    IsZero.isIso (isZero_map_of_preservesZeroMorphisms F (isZero_zero T₁))
      (isZero_map_of_preservesZeroMorphisms G (isZero_zero T₁)) (τ.app 0)⟩

instance isIsoNatTransProperty_stableUnderShift
    {T₁ T₂ : Type*} [Category* T₁] [Category* T₂]
    [HasZeroObject T₁] [HasShift T₁ ℤ] [Preadditive T₁]
    [∀ n : ℤ, (shiftFunctor T₁ n).Additive] [Pretriangulated T₁]
    [HasZeroObject T₂] [HasShift T₂ ℤ] [Preadditive T₂]
    [∀ n : ℤ, (shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    {F G : T₁ ⥤ T₂} [F.CommShift ℤ] [G.CommShift ℤ]
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] :
    (isIsoNatTransProperty τ).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift := fun X hX => by
        have : IsIso (τ.app X) := hX
        change IsIso (τ.app (X⟦n⟧))
        have hcomm := NatTrans.shift_app_comm τ n X
        have hEq : τ.app (X⟦n⟧) =
            (F.commShiftIso n).hom.app X ≫ (τ.app X)⟦n⟧' ≫ (G.commShiftIso n).inv.app X := by
          rw [← Category.assoc, hcomm, Category.assoc, Iso.hom_inv_id_app]
          exact (Category.comp_id _).symm
        rw [hEq]
        infer_instance }

instance isIsoNatTransProperty_isTriangulatedClosed₂
    {T₁ T₂ : Type*} [Category* T₁] [Category* T₂]
    [HasZeroObject T₁] [HasShift T₁ ℤ] [Preadditive T₁]
    [∀ n : ℤ, (shiftFunctor T₁ n).Additive] [Pretriangulated T₁]
    [HasZeroObject T₂] [HasShift T₂ ℤ] [Preadditive T₂]
    [∀ n : ℤ, (shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    {F G : T₁ ⥤ T₂} [F.CommShift ℤ] [G.CommShift ℤ]
    [F.IsTriangulated] [G.IsTriangulated]
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] :
    (isIsoNatTransProperty τ).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ => by
    have : IsIso (τ.app T.obj₁) := h₁
    have : IsIso (τ.app T.obj₃) := h₃
    let φ : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T :=
      { hom₁ := τ.app T.obj₁
        hom₂ := τ.app T.obj₂
        hom₃ := τ.app T.obj₃
        comm₁ := τ.naturality T.mor₁
        comm₂ := τ.naturality T.mor₂
        comm₃ := by
          dsimp [Functor.mapTriangle]
          rw [Category.assoc, NatTrans.shift_app_comm τ (1 : ℤ) T.obj₁, ← τ.naturality_assoc] }
    exact Pretriangulated.isIso₂_of_isIso₁₃ φ
      (F.map_distinguished T hT) (G.map_distinguished T hT) inferInstance inferInstance

/-- Full `ObjectProperty.IsTriangulated` instance for `{ K | IsIso (τ.app K) }`! -/
instance isIsoNatTransProperty_isTriangulated
    {T₁ T₂ : Type*} [Category* T₁] [Category* T₂]
    [HasZeroObject T₁] [HasShift T₁ ℤ] [Preadditive T₁]
    [∀ n : ℤ, (shiftFunctor T₁ n).Additive] [Pretriangulated T₁]
    [HasZeroObject T₂] [HasShift T₂ ℤ] [Preadditive T₂]
    [∀ n : ℤ, (shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    {F G : T₁ ⥤ T₂} [F.CommShift ℤ] [G.CommShift ℤ]
    [F.IsTriangulated] [G.IsTriangulated]
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] :
    (isIsoNatTransProperty τ).IsTriangulated where

/-- **Induced t-Structure Theorem**: for any natural transformation `τ : F ⟶ G` between exact
functors on abelian categories, the triangulated subcategory
`{ K : DerivedCategory C₁ | IsIso (τ.mapDerivedCategory.app K) }` carries a canonical induced
t-structure from `DerivedCategory.TStructure.t`! -/
instance isIsoNatTransProperty_hasInducedTStructure
    {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) :
    (isIsoNatTransProperty τ.mapDerivedCategory).HasInducedTStructure DerivedCategory.TStructure.t := by
  refine ObjectProperty.HasInducedTStructure.mk' fun K hK n => ⟨?_, ?_⟩
  · rw [isIsoNatTransProperty, isIso_mapDerivedCategory_app_iff_homology] at hK ⊢
    intro k
    by_cases hkn : k ≤ n
    · have : IsIso ((DerivedCategory.homologyFunctor C₁ k).map
          ((DerivedCategory.TStructure.t.truncLEι n).app K)) :=
        isIso_homologyFunctor_map_truncLEι_app K n k hkn
      have : IsIso (τ.app ((DerivedCategory.homologyFunctor C₁ k).obj K)) := hK k
      have hEq : τ.app ((DerivedCategory.homologyFunctor C₁ k).obj
            ((DerivedCategory.TStructure.t.truncLE n).obj K)) =
          F.map ((DerivedCategory.homologyFunctor C₁ k).map
            ((DerivedCategory.TStructure.t.truncLEι n).app K)) ≫
          τ.app ((DerivedCategory.homologyFunctor C₁ k).obj K) ≫
          G.map (inv ((DerivedCategory.homologyFunctor C₁ k).map
            ((DerivedCategory.TStructure.t.truncLEι n).app K))) := by
        have hnat := τ.naturality ((DerivedCategory.homologyFunctor C₁ k).map
          ((DerivedCategory.TStructure.t.truncLEι n).app K))
        dsimp only [Functor.id_obj] at hnat
        rw [← Category.assoc, hnat, Category.assoc, ← CategoryTheory.Functor.map_comp,
          IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
      rw [hEq]
      infer_instance
    · have hgt : n < k := Int.lt_of_not_ge hkn
      have hz : IsZero ((DerivedCategory.homologyFunctor C₁ k).obj
          ((DerivedCategory.TStructure.t.truncLE n).obj K)) :=
        (DerivedCategory.isLE_iff _ n).1 inferInstance k hgt
      exact IsZero.isIso (isZero_map_of_preservesZeroMorphisms F hz)
        (isZero_map_of_preservesZeroMorphisms G hz) _
  · rw [isIsoNatTransProperty, isIso_mapDerivedCategory_app_iff_homology] at hK ⊢
    intro k
    by_cases hnk : n ≤ k
    · have : IsIso ((DerivedCategory.homologyFunctor C₁ k).map
          ((DerivedCategory.TStructure.t.truncGEπ n).app K)) :=
        isIso_homologyFunctor_map_truncGEπ_app K n k hnk
      have : IsIso (τ.app ((DerivedCategory.homologyFunctor C₁ k).obj K)) := hK k
      have hEq : τ.app ((DerivedCategory.homologyFunctor C₁ k).obj
            ((DerivedCategory.TStructure.t.truncGE n).obj K)) =
          F.map (inv ((DerivedCategory.homologyFunctor C₁ k).map
            ((DerivedCategory.TStructure.t.truncGEπ n).app K))) ≫
          τ.app ((DerivedCategory.homologyFunctor C₁ k).obj K) ≫
          G.map ((DerivedCategory.homologyFunctor C₁ k).map
            ((DerivedCategory.TStructure.t.truncGEπ n).app K)) := by
        rw [← τ.naturality, ← CategoryTheory.Functor.map_comp_assoc, IsIso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      rw [hEq]
      infer_instance
    · have hlt : k < n := Int.lt_of_not_ge hnk
      have hz : IsZero ((DerivedCategory.homologyFunctor C₁ k).obj
          ((DerivedCategory.TStructure.t.truncGE n).obj K)) :=
        (DerivedCategory.isGE_iff _ n).1 inferInstance k hlt
      exact IsZero.isIso (isZero_map_of_preservesZeroMorphisms F hz)
        (isZero_map_of_preservesZeroMorphisms G hz) _

end TriangulatedIsoSubcategory

end DerivedCondensed
