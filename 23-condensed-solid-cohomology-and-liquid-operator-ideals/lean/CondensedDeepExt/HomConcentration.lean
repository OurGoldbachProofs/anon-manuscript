import CondensedDeepExt.HomComplex

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory
namespace CondensedDeepExt

attribute [local instance] HasDerivedCategory.standard

lemma negative_disappears (X Y : LightCondAb) (i : ℤ) (hi : i < 0) :
    Subsingleton ((singleFunctor LightCondAb 0).obj X ⟶
      ((singleFunctor LightCondAb 0).obj Y)⟦i⟧) := by
  have := TStructure.t.isGE_shift ((singleFunctor LightCondAb 0).obj Y) 0 i (-i) (by omega)
  refine ⟨fun f g => ?_⟩
  exact (TStructure.t.zero f 0 (-i) (by omega)).trans (TStructure.t.zero g 0 (-i) (by omega)).symm

variable {X Y : LightCondAb}

lemma derived_vanishes (i : ℤ)
    (h : ∀ n : ℕ, (n : ℤ) = i → Subsingleton (Ext.{0} X Y n)) :
    IsZero ((homologyFunctor AddCommGrpCat.{1} i).obj (derivedHom X Y)) := by
  have hz : Subsingleton ((homologyFunctor AddCommGrpCat.{1} i).obj (derivedHom X Y)) := by
    by_cases hi : i < 0
    · have := negative_disappears X Y i hi
      exact (derivedHomDegree X Y i).toEquiv.subsingleton
    · lift i to ℕ using (by omega : 0 ≤ i)
      have := h i rfl
      exact (derivedHomExt X Y i).toEquiv.subsingleton
  apply (IsZero.iff_id_eq_zero _).mpr
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  exact fun _ => hz.elim _ _

theorem NullExt.vanishes (h : NullExt X Y) : IsZero (derivedHom X Y) := by
  have h' (i : ℤ) := derived_vanishes (X := X) (Y := Y) i (fun n _ => h n)
  have : (derivedHom X Y).IsLE 0 := (isLE_iff _ _).mpr fun i _ => h' i
  have : (derivedHom X Y).IsGE 1 := (isGE_iff _ _).mpr fun i _ => h' i
  exact (IsZero.iff_id_eq_zero _).mpr (TStructure.t.zero (𝟙 _) 0 1 (by omega))

def SingleHom (X Y : LightCondAb) (k : ℕ) (A : Type 1) [AddCommGroup A] : Prop :=
  Nonempty (derivedHom X Y ≅
    (singleFunctor AddCommGrpCat.{1} (k : ℤ)).obj (AddCommGrpCat.of A))

variable {k : ℕ}

theorem PureExt.single {A : Type 1} [AddCommGroup A] (h : PureExt X Y k A) : SingleHom X Y k A := by
  have vanish (i : ℤ) (hi : i ≠ k) := derived_vanishes (X := X) (Y := Y) i
    (fun n hn => h.2 n (by omega))
  have : (derivedHom X Y).IsLE k := (isLE_iff _ _).mpr fun i hi => vanish i (by omega)
  have : (derivedHom X Y).IsGE k := (isGE_iff _ _).mpr fun i hi => vanish i (by omega)
  obtain ⟨B,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (derivedHom X Y) k
  let α : (homologyFunctor AddCommGrpCat.{1} (k : ℤ)).obj (derivedHom X Y) ≅
      AddCommGrpCat.of A := AddEquiv.toAddCommGrpIso ((derivedHomExt X Y k).trans h.1.some)
  let β := (homologyFunctor AddCommGrpCat.{1} (k : ℤ)).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso AddCommGrpCat.{1} (k : ℤ)).app B
  exact ⟨e ≪≫ (singleFunctor AddCommGrpCat.{1} (k : ℤ)).mapIso (β.symm ≪≫ α)⟩

theorem PureExt.small {A : Type} [AddCommGroup A] (h : PureExt X Y k A) :
    SingleHom X Y k (ULift.{1} A) :=
  PureExt.single ⟨⟨h.1.some.trans AddEquiv.ulift.symm⟩,h.2⟩

end CondensedDeepExt
