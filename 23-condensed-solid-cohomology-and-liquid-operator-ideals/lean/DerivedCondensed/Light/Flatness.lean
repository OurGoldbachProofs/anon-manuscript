import DerivedCondensed.Basic.DerivedAdjunction
import DerivedCondensed.Light.NullSeq
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.Condensed.Light.AB
import Mathlib.RingTheory.Flat.Basic

/-!
# Flatness of Free & Null-Sequence Light Condensed Modules (`DerivedCondensed.Light.Flatness`)

Proves that for every light condensed set `X : LightCondSet.{0}`, the free light condensed
`R`-module `(LightCondensed.free R).obj X` is **flat** in `LightCondMod.{0} R`:
`MonoidalCategory.tensorLeft ((LightCondensed.free R).obj X)` preserves monomorphisms and is
therefore **exact** (preserves both finite limits and finite colimits).

As immediate consequences:
1. Every retract of a flat light condensed module is flat; in particular, the Clausen–Scholze
   null-sequence generator `P_R = R[ℕ∪{∞}] / R[∞]` is **both flat and internally projective**!
2. The tensor–internal-hom adjunction `tensorLeft P ⊣ ihom P` lifts directly (via
   `mapDerivedCategoryAdjunction`) to an unbounded triangulated adjunction
   `P ⊗^L (-) ⊣ R ihom(P, -)` on `DerivedCategory (LightCondMod.{0} R)`, with exact mate
   compatibility for every `φ : P ⟶ P`.
3. For every `A M : LightCondMod.{0} R` and `n : ℕ`, we obtain the additive equivalence
   `Ext (P ⊗ A) M n ≃+ Ext A ((ihom P).obj M) n`, intertwining precomposition with
   `φ ▷ A` and postcomposition with `(MonoidalClosed.pre φ).app M`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DerivedCondensed.Light

open CategoryTheory Limits MonoidalCategory MonoidalClosed Functor Functor.Monoidal
  LightCondensed Abelian

section Flatness

variable {R : Type} [CommRing R]

/-- For every `P : LightCondMod.{0} R`, `tensorLeft P` preserves finite colimits (as a left
adjoint). -/
noncomputable instance tensorLeft_preservesFiniteColimits (P : LightCondMod.{0} R) :
    PreservesFiniteColimits (tensorLeft P) :=
  inferInstance

/-- For every `P : LightCondMod.{0} R`, `tensorLeft P` is an additive functor. -/
noncomputable instance tensorLeft_additive (P : LightCondMod.{0} R) :
    (tensorLeft P).Additive := by
  have : PreservesBinaryBiproducts (tensorLeft P) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Core presheaf-level flatness lemma: for any `X : LightCondSet.{0}`, tensoring with the
presheaf of free `R`-modules `X.obj ⋙ ModuleCat.free R` preserves monomorphisms in the presheaf
category `LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} R`. -/
lemma mono_whiskerLeft_presheafFree (X : LightCondSet.{0})
    {F G : LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} R} (f : F ⟶ G) [Mono f] :
    Mono ((X.obj ⋙ ModuleCat.free R) ◁ f) := by
  have : ∀ S : LightProfinite.{0}ᵒᵖ, Mono (((X.obj ⋙ ModuleCat.free R) ◁ f).app S) := by
    intro S
    have hmonoS : Mono (f.app S) := inferInstance
    have hinjS : Function.Injective (f.app S).hom :=
      (ModuleCat.mono_iff_injective (f.app S)).mp hmonoS
    have hflat : Module.Flat R ((ModuleCat.free R).obj (X.obj.obj S)) := by
      change Module.Flat R (X.obj.obj S →₀ R)
      exact Module.Flat.of_free
    have hinjTens : Function.Injective
        ((f.app S).hom.lTensor ((ModuleCat.free R).obj (X.obj.obj S))) :=
      Module.Flat.lTensor_preserves_injective_linearMap (f.app S).hom hinjS
    change Mono (((ModuleCat.free R).obj (X.obj.obj S)) ◁ f.app S)
    rw [ModuleCat.mono_iff_injective]
    exact hinjTens
  exact NatTrans.mono_of_mono_app _

/-- Every free light condensed `R`-module `(LightCondensed.free R).obj X` is **flat**:
`tensorLeft ((LightCondensed.free R).obj X)` preserves monomorphisms in `LightCondMod.{0} R`. -/
instance preservesMonomorphisms_tensorLeft_free (X : LightCondSet.{0}) :
    (tensorLeft ((LightCondensed.free R).obj X)).PreservesMonomorphisms where
  preserves {A B} f hf := by
    let J := coherentTopology LightProfinite.{0}
    let L := presheafToSheaf J (ModuleCat.{0} R)
    let adj := sheafificationAdjunction J (ModuleCat.{0} R)
    let F₀ : LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} R := X.obj ⋙ ModuleCat.free R
    have hmono_hom : Mono f.hom :=
      (sheafToPresheaf J (ModuleCat.{0} R)).map_mono f
    have hmono_pre : Mono (F₀ ◁ f.hom) := mono_whiskerLeft_presheafFree X f.hom
    have hmono_sh : Mono (L.map (F₀ ◁ f.hom)) := L.map_mono (F₀ ◁ f.hom)
    let eA : L.obj F₀ ⊗ A ≅ L.obj (F₀ ⊗ A.obj) :=
      (Iso.refl (L.obj F₀) ⊗ᵢ (asIso (adj.counit.app A)).symm) ≪≫ Functor.Monoidal.μIso L F₀ A.obj
    let eB : L.obj F₀ ⊗ B ≅ L.obj (F₀ ⊗ B.obj) :=
      (Iso.refl (L.obj F₀) ⊗ᵢ (asIso (adj.counit.app B)).symm) ≪≫ Functor.Monoidal.μIso L F₀ B.obj
    have hsq : eA.hom ≫ L.map (F₀ ◁ f.hom) = (L.obj F₀ ◁ f) ≫ eB.hom := by
      dsimp only [eA, eB, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
        Functor.Monoidal.μIso_hom]
      rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural_right L F₀ f.hom]
      have hnat : inv (adj.counit.app A) ≫ L.map f.hom = f ≫ inv (adj.counit.app B) := by
        rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
        exact adj.counit.naturality f
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      change (𝟙 (L.obj F₀) ⊗ₘ inv (adj.counit.app A)) ≫ (L.obj F₀ ◁ L.map f.hom) =
        (L.obj F₀ ◁ f) ≫ (𝟙 (L.obj F₀) ⊗ₘ inv (adj.counit.app B))
      simp only [MonoidalCategory.id_tensorHom, ← MonoidalCategory.whiskerLeft_comp, hnat]
    have hEq : L.obj F₀ ◁ f = eA.hom ≫ L.map (F₀ ◁ f.hom) ≫ eB.inv := by
      rw [← Category.assoc, hsq, Category.assoc, eB.hom_inv_id, Category.comp_id]
    change Mono (L.obj F₀ ◁ f)
    rw [hEq]
    have : Mono eA.hom := inferInstance
    have : Mono eB.inv := inferInstance
    exact mono_comp _ _

/-- Every flat object `P` (`(tensorLeft P).PreservesMonomorphisms`) has exact `tensorLeft P`
(preserving homology and finite limits). -/
lemma tensorLeft_preservesHomology_of_preservesMono (P : LightCondMod.{0} R)
    [(tensorLeft P).PreservesMonomorphisms] :
    (tensorLeft P).PreservesHomology :=
  (tensorLeft P).preservesHomology_of_preservesMonos_and_cokernels

/-- Every flat object `P` (`(tensorLeft P).PreservesMonomorphisms`) has finite-limit-preserving
`tensorLeft P`. -/
lemma tensorLeft_preservesFiniteLimits_of_preservesMono (P : LightCondMod.{0} R)
    [(tensorLeft P).PreservesMonomorphisms] :
    PreservesFiniteLimits (tensorLeft P) := by
  have := tensorLeft_preservesHomology_of_preservesMono P
  exact (tensorLeft P).preservesFiniteLimits_of_preservesHomology

/-- For every `X : LightCondSet.{0}`, `tensorLeft ((LightCondensed.free R).obj X)` is exact
(preserves finite limits). -/
noncomputable instance preservesFiniteLimits_tensorLeft_free (X : LightCondSet.{0}) :
    PreservesFiniteLimits (tensorLeft ((LightCondensed.free R).obj X)) :=
  tensorLeft_preservesFiniteLimits_of_preservesMono ((LightCondensed.free R).obj X)

/-- Flatness (`PreservesMonomorphisms (tensorLeft -)`) is closed under retracts. -/
lemma preservesMonomorphisms_tensorLeft_of_retract {P Q : LightCondMod.{0} R}
    (ret : Retract P Q) [(tensorLeft Q).PreservesMonomorphisms] :
    (tensorLeft P).PreservesMonomorphisms where
  preserves {A B} f hf := by
    have hQ : Mono (Q ◁ f) := (tensorLeft Q).map_mono f
    constructor
    intro Z g₁ g₂ hEq
    have hret : Mono (ret.i ▷ A) := by
      refine ⟨fun {W} u₁ u₂ h => ?_⟩
      have h' := congrArg (fun k => k ≫ ret.r ▷ A) h
      simpa only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, ret.retract,
        MonoidalCategory.id_whiskerRight, Category.comp_id] using h'
    apply (cancel_mono (ret.i ▷ A)).mp
    apply (cancel_mono (Q ◁ f)).mp
    have hcomm : ∀ g : Z ⟶ P ⊗ A,
        (g ≫ ret.i ▷ A) ≫ Q ◁ f = (g ≫ P ◁ f) ≫ ret.i ▷ B := fun g => by
      rw [Category.assoc, Category.assoc, MonoidalCategory.whisker_exchange]
    change g₁ ≫ P ◁ f = g₂ ≫ P ◁ f at hEq
    rw [hcomm g₁, hcomm g₂, hEq]

/-- The Clausen–Scholze null-sequence module `P_R = R[ℕ∪{∞}] / R[∞]` is flat:
`tensorLeft (nullSeqQuotientMod R)` preserves monomorphisms. -/
instance preservesMonomorphisms_tensorLeft_nullSeqQuotientMod (R : Type) [CommRing R] :
    (tensorLeft (nullSeqQuotientMod R)).PreservesMonomorphisms :=
  preservesMonomorphisms_tensorLeft_of_retract (nullSeqQuotientModRetract R)

/-- `tensorLeft (nullSeqQuotientMod R)` is exact (preserves finite limits). -/
noncomputable instance preservesFiniteLimits_tensorLeft_nullSeqQuotientMod
    (R : Type) [CommRing R] :
    PreservesFiniteLimits (tensorLeft (nullSeqQuotientMod R)) :=
  tensorLeft_preservesFiniteLimits_of_preservesMono (nullSeqQuotientMod R)

end Flatness

section DerivedAdjunctionAndExt

/-- Unbounded derived tensor–internal-hom adjunction
`P ⊗^L (-) ⊣ R ihom(P, -)` on `DerivedCategory (LightCondMod.{0} R)` for any flat and internally
projective `P : LightCondMod.{0} R`. -/
noncomputable def derivedTensorInternalHomAdjunction
    {R : Type} [CommRing R] [HasDerivedCategory (LightCondMod.{0} R)]
    (P : LightCondMod.{0} R) [InternallyProjective P] [PreservesFiniteLimits (tensorLeft P)] :
    (tensorLeft P).mapDerivedCategory ⊣ (ihom P).mapDerivedCategory :=
  DerivedCondensed.mapDerivedCategoryAdjunction (ihom.adjunction P)

/-- Unbounded derived tensor–internal-hom adjunction for the null-sequence generator
`P_R = R[ℕ∪{∞}] / R[∞]`. -/
noncomputable def derivedTensorNullSeqAdjunction
    (R : Type) [CommRing R] [HasDerivedCategory (LightCondMod.{0} R)] :
    (tensorLeft (nullSeqQuotientMod R)).mapDerivedCategory ⊣
      (ihom (nullSeqQuotientMod R)).mapDerivedCategory :=
  derivedTensorInternalHomAdjunction (nullSeqQuotientMod R)

/-- Unbounded derived tensor–internal-hom adjunction for `R[ℕ∪{∞}]`. -/
noncomputable def derivedTensorFreeNullSeqAdjunction
    (R : Type) [CommRing R] [HasDerivedCategory (LightCondMod.{0} R)] :
    (tensorLeft (freeNullSeqMod R)).mapDerivedCategory ⊣
      (ihom (freeNullSeqMod R)).mapDerivedCategory :=
  derivedTensorInternalHomAdjunction (freeNullSeqMod R)

/-- Derived mate compatibility: for any flat, internally projective `P : LightCondMod.{0} R`
and endomorphism `φ : P ⟶ P`, precomposition with `((tensoringLeft _).map φ).mapDerivedCategory`
corresponds under `derivedTensorInternalHomAdjunction P` to postcomposition with
`(MonoidalClosed.pre φ).mapDerivedCategory`. -/
lemma derivedTensorInternalHomAdjunction_pre_mate
    {R : Type} [CommRing R] [HasDerivedCategory (LightCondMod.{0} R)]
    {P : LightCondMod.{0} R} [InternallyProjective P] [PreservesFiniteLimits (tensorLeft P)]
    (φ : P ⟶ P) (X Y : DerivedCategory (LightCondMod.{0} R))
    (g : (tensorLeft P).mapDerivedCategory.obj X ⟶ Y) :
    (derivedTensorInternalHomAdjunction P).homEquiv X Y
        (((tensoringLeft (LightCondMod.{0} R)).map φ).mapDerivedCategory.app X ≫ g) =
      (derivedTensorInternalHomAdjunction P).homEquiv X Y g ≫
        (MonoidalClosed.pre φ).mapDerivedCategory.app Y := by
  exact DerivedCondensed.mapDerivedCategoryAdjunction_homEquiv_mate
    (ihom.adjunction P) (ihom.adjunction P)
    ((tensoringLeft (LightCondMod.{0} R)).map φ) (MonoidalClosed.pre φ)
    (fun A => (MonoidalClosed.coev_app_comp_pre_app (X := A) φ).symm) X Y g

/-- Higher `Ext` tensor–internal-hom adjunction in `LightCondMod.{0} R` (using Mathlib's
small `HasExt.{0}` from `IsGrothendieckAbelian`): for any flat, internally projective `P`,
`Ext^n(P ⊗ A, M) ≃+ Ext^n(A, (ihom P).obj M)` for every `A M` and `n : ℕ`. -/
noncomputable def extTensorInternalHomEquiv
    {R : Type} [CommRing R]
    (P : LightCondMod.{0} R) [InternallyProjective P] [PreservesFiniteLimits (tensorLeft P)]
    (A M : LightCondMod.{0} R) (n : ℕ) :
    Ext.{0} (P ⊗ A) M n ≃+ Ext.{0} A ((ihom P).obj M) n :=
  (ihom.adjunction P).extEquiv

/-- Mate compatibility on higher `Ext^n`: precomposition with `φ ▷ A` on `Ext^n(P ⊗ A, M)`
corresponds under `extTensorInternalHomEquiv` to postcomposition with `(MonoidalClosed.pre φ).app M`
on `Ext^n(A, (ihom P).obj M)`. -/
lemma extTensorInternalHomEquiv_pre_mate
    {R : Type} [CommRing R]
    {P : LightCondMod.{0} R} [InternallyProjective P] [PreservesFiniteLimits (tensorLeft P)]
    (φ : P ⟶ P) (A M : LightCondMod.{0} R) (n : ℕ) (e : Ext.{0} (P ⊗ A) M n) :
    extTensorInternalHomEquiv P A M n ((Ext.mk₀ (φ ▷ A)).comp e (zero_add n)) =
      (extTensorInternalHomEquiv P A M n e).comp
        (Ext.mk₀ ((MonoidalClosed.pre φ).app M)) (add_zero n) := by
  dsimp only [extTensorInternalHomEquiv]
  rw [Adjunction.extEquiv_apply, Adjunction.extEquiv_apply]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n), Ext.mk₀_comp_mk₀]
  have hcoev :
      (ihom.adjunction P).unit.app A ≫ (ihom P).map (φ ▷ A) =
        (ihom.adjunction P).unit.app A ≫ (MonoidalClosed.pre φ).app (P ⊗ A) :=
    (MonoidalClosed.coev_app_comp_pre_app (X := A) φ).symm
  rw [hcoev, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n)]
  rw [← Ext.mapExactFunctor_comp_mk₀_natTransApp e (MonoidalClosed.pre φ),
    ← Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)]

/-- Corollary: if `M : LightCondMod.{0} R` is `φ`-local (`IsEndoLocal φ M`), then for EVERY
`A : LightCondMod.{0} R` and EVERY `n : ℕ`, precomposition with `φ ▷ A : P ⊗ A ⟶ P ⊗ A` is a
**bijection** on `Ext^n(P ⊗ A, M)`! -/
theorem ext_precomp_bijective_of_isEndoLocal
    {R : Type} [CommRing R]
    {P : LightCondMod.{0} R} [InternallyProjective P] [PreservesFiniteLimits (tensorLeft P)]
    {φ : P ⟶ P} {M : LightCondMod.{0} R} (hM : IsEndoLocal φ M)
    (A : LightCondMod.{0} R) (n : ℕ) :
    Function.Bijective (fun e : Ext.{0} (P ⊗ A) M n =>
      (Ext.mk₀ (φ ▷ A)).comp e (zero_add n)) := by
  have : IsIso ((MonoidalClosed.pre φ).app M) := hM
  let e_iso : (ihom P).obj M ≅ (ihom P).obj M := asIso ((MonoidalClosed.pre φ).app M)
  have hpost : Function.Bijective
      (fun x : Ext.{0} A ((ihom P).obj M) n =>
        x.comp (Ext.mk₀ e_iso.hom) (add_zero n)) := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ h
      have h' := congrArg (fun z => z.comp (Ext.mk₀ e_iso.inv) (add_zero n)) h
      rw [Ext.comp_assoc x₁ (Ext.mk₀ e_iso.hom) (Ext.mk₀ e_iso.inv) (add_zero n) (zero_add 0)
        (add_zero n),
        Ext.comp_assoc x₂ (Ext.mk₀ e_iso.hom) (Ext.mk₀ e_iso.inv) (add_zero n) (zero_add 0)
        (add_zero n),
        Ext.mk₀_comp_mk₀, e_iso.hom_inv_id, Ext.comp_mk₀_id, Ext.comp_mk₀_id] at h'
      exact h'
    · intro y
      refine ⟨y.comp (Ext.mk₀ e_iso.inv) (add_zero n), ?_⟩
      dsimp only
      rw [Ext.comp_assoc y (Ext.mk₀ e_iso.inv) (Ext.mk₀ e_iso.hom) (add_zero n) (zero_add 0)
        (add_zero n),
        Ext.mk₀_comp_mk₀, e_iso.inv_hom_id, Ext.comp_mk₀_id]
  let equiv := extTensorInternalHomEquiv P A M n
  have hcomm :
      (fun x => x.comp (Ext.mk₀ e_iso.hom) (add_zero n)) ∘ equiv =
        equiv ∘ (fun e : Ext.{0} (P ⊗ A) M n => (Ext.mk₀ (φ ▷ A)).comp e (zero_add n)) := by
    ext e
    exact (extTensorInternalHomEquiv_pre_mate φ A M n e).symm
  have hcomp : Function.Bijective
      (equiv ∘ (fun e : Ext.{0} (P ⊗ A) M n => (Ext.mk₀ (φ ▷ A)).comp e (zero_add n))) := by
    rw [← hcomm]
    exact hpost.comp equiv.bijective
  exact (Function.Bijective.of_comp_iff' equiv.bijective _).mp hcomp

end DerivedAdjunctionAndExt

end DerivedCondensed.Light
