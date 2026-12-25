import CondensedDeepExt.HomLocal
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex.HomComplex
namespace CondensedDeepExt

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

def transportHom {C : Type*} [Category* C] [Preadditive C] {X Y X' Y' : C}
    (a : X ≅ X') (b : Y ≅ Y') : (X ⟶ Y) ≃+ (X' ⟶ Y') where
  toEquiv := a.homCongr b
  map_add' f g := by
    change a.homCongr b (f+g) = a.homCongr b f + a.homCongr b g
    rw [Iso.homCongr_apply, Iso.homCongr_apply, Iso.homCongr_apply,
      Preadditive.add_comp, Preadditive.comp_add]

section General
variable {C : Type*} [Category* C] [Abelian C]

/-- Cohomology of the genuine Hom complex with K-injective target
computes the morphism groups in the derived category. -/
def homologyShift (K L : CochainComplex C ℤ) [L.IsKInjective] (i : ℤ) :
    (CochainComplex.HomComplex K L).homology i ≃+ (Q.obj K ⟶ (Q.obj L)⟦i⟧) := by
  let t := HomotopyCategory.quotient C (.up ℤ)
  let e : (t.obj K ⟶ t.obj (L⟦i⟧)) ≃+ (Qh.obj (t.obj K) ⟶ Qh.obj (t.obj (L⟦i⟧))) :=
    AddEquiv.ofBijective Qh.mapAddHom (CochainComplex.IsKInjective.Qh_map_bijective
      (t.obj K) (L⟦i⟧))
  exact (((homologyAddEquiv K L i).trans CohomologyClass.homAddEquiv).trans e).trans
    (transportHom ((quotientCompQhIso C).app K)
      (((quotientCompQhIso C).app (L⟦i⟧)) ≪≫ (Q.commShiftIso i).app L))

variable [EnoughInjectives C]

lemma exists_replacement (Y : C) :
    ∃ L : CochainComplex C ℤ, L.IsKInjective ∧
      Nonempty (Q.obj L ≅ (singleFunctor C 0).obj Y) := by
  obtain ⟨L,f,hf,hL,hb⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((CochainComplex.singleFunctor C 0).obj Y) 0
  exact ⟨L,CochainComplex.isKInjective_of_injective L 0, ⟨(asIso (Q.map f)).symm⟩⟩

def replacement (Y : C) : CochainComplex C ℤ := (exists_replacement Y).choose

lemma replacement_injective (Y : C) : (replacement Y).IsKInjective :=
  (exists_replacement Y).choose_spec.1

def replacementIso (Y : C) : Q.obj (replacement Y) ≅ (singleFunctor C 0).obj Y :=
  (exists_replacement Y).choose_spec.2.some

end General

abbrev AbDerived := DerivedCategory AddCommGrpCat.{1}

/-- External derived Hom as an object of the derived category of abelian groups. -/
def derivedHom (X Y : LightCondAb) : AbDerived :=
  Q.obj (CochainComplex.HomComplex ((CochainComplex.singleFunctor LightCondAb 0).obj X)
    (replacement Y))

def derivedHomDegree (X Y : LightCondAb) (i : ℤ) :
    ((homologyFunctor AddCommGrpCat.{1} i).obj (derivedHom X Y)) ≃+
      ((singleFunctor LightCondAb 0).obj X ⟶ ((singleFunctor LightCondAb 0).obj Y)⟦i⟧) := by
  have := replacement_injective Y
  exact ((((homologyFunctorFactors AddCommGrpCat.{1} i).app _).addCommGroupIsoToAddEquiv.trans
    (homologyShift ((CochainComplex.singleFunctor LightCondAb 0).obj X) (replacement Y) i)).trans
      (transportHom (Iso.refl _) ((shiftFunctor _ i).mapIso (replacementIso Y))))

def derivedHomExt (X Y : LightCondAb) (n : ℕ) :
    ((homologyFunctor AddCommGrpCat.{1} (n : ℤ)).obj (derivedHom X Y)) ≃+ Ext.{0} X Y n :=
  (derivedHomDegree X Y n).trans Ext.homAddEquiv.symm

end CondensedDeepExt
