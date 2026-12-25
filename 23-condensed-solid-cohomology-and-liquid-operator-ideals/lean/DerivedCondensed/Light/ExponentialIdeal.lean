import DerivedCondensed.Light.DerivedSolid
import DerivedCondensed.AnalyticRing.LightAnalyticRing

/-!
# Exponential Ideal Property for Derived Light Solid & Gaseous Modules (`DerivedCondensed.Light.ExponentialIdeal`)

Proves the **Internal-Hom / Exponential Ideal Theorem** (Clausen–Scholze, *Analytic Stacks*
Lecture 5) in full generality for ANY symmetric closed monoidal category and specializes it to
`LightCondMod.{0} R` and `DerivedCategory (LightCondMod.{0} R)`:

1. **Symmetric Closed Swap (`ihomSwapIso`)**:
   `(ihom P).obj ((ihom A).obj M) ≅ (ihom A).obj ((ihom P).obj M)`, naturally intertwining
   `(MonoidalClosed.pre φ).app ((ihom A).obj M)` with `(ihom A).map ((MonoidalClosed.pre φ).app M)`.
2. **Abelian Exponential Ideal (`isEndoLocal_ihom`, `isLightSolid_ihom`)**:
   For **EVERY** `A : LightCondMod.{0} R` (not necessarily solid or flat!) and every light solid
   (resp. `φ`-local) `M : LightCondMod.{0} R`, the internal hom `(ihom A).obj M` is light solid
   (resp. `φ`-local).
3. **Unbounded Derived Exponential Ideal (`isDerivedEndoLocal_derivedInternalHom`,
   `isDerivedLightSolid_derivedInternalHom`)**:
   For **EVERY** internally projective `Q : LightCondMod.{0} R` and every derived light solid
   (resp. derived `φ`-local / gaseous) complex `K : DerivedCategory (LightCondMod.{0} R)`,
   the unbounded derived internal hom `(derivedInternalHom Q).obj K` remains derived light solid
   (resp. derived `φ`-local / gaseous)!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DerivedCondensed.Light

open CategoryTheory Limits MonoidalCategory MonoidalClosed SymmetricCategory BraidedCategory
open DerivedCondensed.AnalyticRing

section SymmetricMonoidalSwap

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- Canonical swap isomorphism `P ⊗ (A ⊗ X) ≅ A ⊗ (P ⊗ X)` in a symmetric monoidal category. -/
noncomputable def tensorLeftSwapIso (P A X : C) : P ⊗ (A ⊗ X) ≅ A ⊗ (P ⊗ X) :=
  (α_ P A X).symm ≪≫ ((β_ P A) ⊗ᵢ Iso.refl X) ≪≫ (α_ A P X)

@[reassoc]
lemma tensorLeftSwapIso_hom_inv (P A X : C) :
    (tensorLeftSwapIso P A X).hom ≫ (tensorLeftSwapIso A P X).hom = 𝟙 (P ⊗ (A ⊗ X)) := by
  dsimp only [tensorLeftSwapIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  have hsym : ((β_ P A).hom ⊗ₘ 𝟙 X) ≫ ((β_ A P).hom ⊗ₘ 𝟙 X) = 𝟙 ((P ⊗ A) ⊗ X) := by
    simp only [MonoidalCategory.tensorHom_id, ← MonoidalCategory.comp_whiskerRight,
      SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight]
  rw [reassoc_of% hsym, Iso.inv_hom_id]

@[reassoc]
lemma tensorLeftSwapIso_natural_right (P A : C) {X Y : C} (f : X ⟶ Y) :
    (P ◁ (A ◁ f)) ≫ (tensorLeftSwapIso P A Y).hom =
      (tensorLeftSwapIso P A X).hom ≫ (A ◁ (P ◁ f)) := by
  dsimp only [tensorLeftSwapIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
  rw [associator_inv_naturality_right_assoc, Category.assoc, Category.assoc]
  congr 1
  have hmid : ((P ⊗ A) ◁ f) ≫ ((β_ P A).hom ⊗ₘ 𝟙 Y) =
      ((β_ P A).hom ⊗ₘ 𝟙 X) ≫ ((A ⊗ P) ◁ f) := by
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.whisker_exchange]
  rw [← Category.assoc, hmid, Category.assoc, associator_naturality_right]

@[reassoc]
lemma tensorLeftSwapIso_natural_left {P₁ P₂ : C} (φ : P₁ ⟶ P₂) (A X : C) :
    (φ ▷ (A ⊗ X)) ≫ (tensorLeftSwapIso P₂ A X).hom =
      (tensorLeftSwapIso P₁ A X).hom ≫ (A ◁ (φ ▷ X)) := by
  dsimp only [tensorLeftSwapIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
  rw [associator_inv_naturality_left_assoc, Category.assoc, Category.assoc]
  congr 1
  have hmid : ((φ ▷ A) ▷ X) ≫ ((β_ P₂ A).hom ⊗ₘ 𝟙 X) =
      ((β_ P₁ A).hom ⊗ₘ 𝟙 X) ≫ ((A ◁ φ) ▷ X) := by
    simp only [MonoidalCategory.tensorHom_id, ← MonoidalCategory.comp_whiskerRight,
      BraidedCategory.braiding_naturality_left]
  rw [← Category.assoc, hmid, Category.assoc, associator_naturality_middle]

end SymmetricMonoidalSwap

section SymmetricMonoidalClosedSwap

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- Forward morphism `(ihom P).obj ((ihom A).obj M) ⟶ (ihom A).obj ((ihom P).obj M)`. -/
noncomputable def ihomSwapHom (P A M : C) :
    (ihom P).obj ((ihom A).obj M) ⟶ (ihom A).obj ((ihom P).obj M) :=
  MonoidalClosed.curry
    (MonoidalClosed.curry
      ((tensorLeftSwapIso P A ((ihom P).obj ((ihom A).obj M))).hom ≫
        (A ◁ (ihom.ev P).app ((ihom A).obj M)) ≫ (ihom.ev A).app M))

lemma uncurry_uncurry_ihomSwapHom (P A M : C) :
    MonoidalClosed.uncurry (MonoidalClosed.uncurry (ihomSwapHom P A M)) =
      (tensorLeftSwapIso P A ((ihom P).obj ((ihom A).obj M))).hom ≫
        (A ◁ (ihom.ev P).app ((ihom A).obj M)) ≫ (ihom.ev A).app M := by
  unfold ihomSwapHom
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]

lemma ihomSwapHom_comp_symm (P A M : C) :
    ihomSwapHom P A M ≫ ihomSwapHom A P M = 𝟙 ((ihom P).obj ((ihom A).obj M)) := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    uncurry_uncurry_ihomSwapHom, tensorLeftSwapIso_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hev1 :
      (A ◁ ihomSwapHom P A M) ≫ (ihom.ev A).app ((ihom P).obj M) =
        MonoidalClosed.uncurry (ihomSwapHom P A M) :=
    (MonoidalClosed.uncurry_eq (ihomSwapHom P A M)).symm
  rw [hev1, ← MonoidalClosed.uncurry_eq, uncurry_uncurry_ihomSwapHom,
    tensorLeftSwapIso_hom_inv_assoc]
  have hid : MonoidalClosed.uncurry (𝟙 ((ihom P).obj ((ihom A).obj M))) =
      (ihom.ev P).app ((ihom A).obj M) := by
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [hid, MonoidalClosed.uncurry_eq]

/-- Canonical swap isomorphism `(ihom P).obj ((ihom A).obj M) ≅ (ihom A).obj ((ihom P).obj M)`
in any symmetric closed monoidal category. -/
noncomputable def ihomSwapIso (P A M : C) :
    (ihom P).obj ((ihom A).obj M) ≅ (ihom A).obj ((ihom P).obj M) where
  hom := ihomSwapHom P A M
  inv := ihomSwapHom A P M
  hom_inv_id := ihomSwapHom_comp_symm P A M
  inv_hom_id := ihomSwapHom_comp_symm A P M

/-- Naturality of `ihomSwapIso` with respect to `MonoidalClosed.pre φ`:
precomposition with `φ : P₁ ⟶ P₂` on `ihom P₂ (ihom A M)` corresponds under `ihomSwapIso` to
`(ihom A).map ((MonoidalClosed.pre φ).app M)`. -/
lemma ihomSwapHom_pre_natural {P₁ P₂ : C} (φ : P₁ ⟶ P₂) (A M : C) :
    (MonoidalClosed.pre φ).app ((ihom A).obj M) ≫ ihomSwapHom P₁ A M =
      ihomSwapHom P₂ A M ≫ (ihom A).map ((MonoidalClosed.pre φ).app M) := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    uncurry_uncurry_ihomSwapHom, tensorLeftSwapIso_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalClosed.id_tensor_pre_app_comp_ev, MonoidalCategory.whiskerLeft_comp_assoc,
    ← tensorLeftSwapIso_natural_left_assoc]
  symm
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app,
    uncurry_uncurry_ihomSwapHom]

end SymmetricMonoidalClosedSwap

section LightCondensedExponentialIdeal

variable {R : Type} [CommRing R]

/-- **Abelian Exponential Ideal Theorem**: for ANY `P, A, M : LightCondMod.{0} R` and any
endomorphism `φ : P ⟶ P`, if `M` is `φ`-local (`IsEndoLocal φ M`), then `(ihom A).obj M` is
also `φ`-local! (No solidity, flatness, or projectivity assumption on `A` is needed.) -/
theorem isEndoLocal_ihom {P : LightCondMod.{0} R} (φ : P ⟶ P)
    (A M : LightCondMod.{0} R) (hM : IsEndoLocal φ M) :
    IsEndoLocal φ ((ihom A).obj M) := by
  have : IsIso ((MonoidalClosed.pre φ).app M) := hM
  let e := ihomSwapIso P A M
  have hcomm : (MonoidalClosed.pre φ).app ((ihom A).obj M) ≫ e.hom =
      e.hom ≫ (ihom A).map ((MonoidalClosed.pre φ).app M) :=
    ihomSwapHom_pre_natural φ A M
  have hEq : (MonoidalClosed.pre φ).app ((ihom A).obj M) =
      e.hom ≫ (ihom A).map ((MonoidalClosed.pre φ).app M) ≫ e.inv := by
    rw [← Category.assoc, ← hcomm, Category.assoc, e.hom_inv_id, Category.comp_id]
  unfold IsEndoLocal
  rw [hEq]
  infer_instance

/-- **Abelian Exponential Ideal Theorem for Light Solid Modules**: for EVERY `A : LightCondMod.{0} R`
and EVERY light solid `M : LightCondMod.{0} R`, the internal hom `(ihom A).obj M` is light solid! -/
theorem isLightSolid_ihom (A M : LightCondMod.{0} R) (hM : IsLightSolid M) :
    IsLightSolid ((ihom A).obj M) :=
  isEndoLocal_ihom (nullSeqSolidOp R) A M hM

/-- **Unbounded Derived Exponential Ideal Theorem**: for ANY internally projective
`P, Q : LightCondMod.{0} R`, any endomorphism `φ : P ⟶ P`, and any derived `φ`-local complex
`K : DerivedCategory (LightCondMod.{0} R)`, the derived internal hom `(derivedInternalHom Q).obj K`
is derived `φ`-local! -/
theorem isDerivedEndoLocal_derivedInternalHom [HasDerivedCategory (LightCondMod.{0} R)]
    {P : LightCondMod.{0} R} [InternallyProjective P] (φ : P ⟶ P)
    (Q : LightCondMod.{0} R) [InternallyProjective Q]
    (K : DerivedCategory (LightCondMod.{0} R)) (hK : IsDerivedEndoLocal φ K) :
    IsDerivedEndoLocal φ ((derivedInternalHom Q).obj K) := by
  rw [isDerivedEndoLocal_iff_homology] at hK ⊢
  intro n
  exact isEndoLocal_of_iso (isEndoLocal_ihom φ Q _ (hK n))
    ((derivedInternalHomHomologyIso Q n).app K).symm

/-- **Unbounded Derived Exponential Ideal Theorem for Light Solid Modules**: for ANY internally
projective `Q : LightCondMod.{0} R` and any derived light solid complex `K`,
`R ihom(Q, K)` is derived light solid! -/
theorem isDerivedLightSolid_derivedInternalHom [HasDerivedCategory (LightCondMod.{0} R)]
    (Q : LightCondMod.{0} R) [InternallyProjective Q]
    (K : DerivedCategory (LightCondMod.{0} R)) (hK : IsDerivedLightSolid K) :
    IsDerivedLightSolid ((derivedInternalHom Q).obj K) :=
  isDerivedEndoLocal_derivedInternalHom (nullSeqSolidOp R) Q K hK

/-- **Derived Exponential Ideal Theorem for Any Endo-Local Analytic Ring `𝒜`** (covering BOTH
solid `R_■` AND gaseous `(R, 1 - r · shift)`!): `R ihom(Q, -)` preserves `D_𝒜(R)` for every
internally projective `Q`. -/
theorem isDerivedComplete_derivedInternalHom [HasDerivedCategory (LightCondMod.{0} R)]
    (𝒜 : LightEndoAnalyticStructure R)
    (Q : LightCondMod.{0} R) [InternallyProjective Q]
    (K : DerivedCategory (LightCondMod.{0} R)) (hK : 𝒜.IsDerivedComplete K) :
    𝒜.IsDerivedComplete ((derivedInternalHom Q).obj K) :=
  isDerivedEndoLocal_derivedInternalHom 𝒜.endo Q K hK

end LightCondensedExponentialIdeal

end DerivedCondensed.Light
