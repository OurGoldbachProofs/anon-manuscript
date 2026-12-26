import CondensedFrontier.InternalDual
import CondensedFrontier.Corona
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard
local notation "I" => (𝟙_ DSolid)
local notation "P₀" => LiquidNullSequence.Free Point
variable {p : ℕ} {X Y : A}

def arrows (h : IsLightSolid Y) : (X ⟶ Y) ≃ (D₀ X ⟶ D₀ Y) :=
  ((Functor.FullyFaithful.ofFullyFaithful (singleFunctor A 0)).homEquiv.trans
    (derivedReflection.homEquiv _ (C Y h)).symm).trans
    ((Iso.refl _).homCongr (reflectIso _ h).symm)

lemma arrows_apply (h : IsLightSolid Y) (f : X ⟶ Y) : arrows h f = fromHeart.map f := by
  change (Iso.refl _).homCongr (reflectIso _ h).symm
    ((derivedReflection.homEquiv _ (C Y h)).symm ((singleFunctor A 0).map f)) = _
  rw [Iso.homCongr_apply,Iso.refl_inv,Category.id_comp,Iso.symm_hom]
  erw [Adjunction.homEquiv_counit,Category.assoc]
  change fromHeart.map f ≫ (reflectIso _ h).hom ≫ (reflectIso _ h).inv = _
  rw [Iso.hom_inv_id,Category.comp_id]

def unitIso : D₀ P₀ ≅ I := fromHeart.mapIso atUnit ≪≫ baseIso

def atom (h : IsLightSolid X) : Points X ≃ (I ⟶ D₀ X) :=
  (arrows h).trans (unitIso.homCongr (Iso.refl _))

lemma atom_apply (h : IsLightSolid X) (u : Points X) :
    atom h u = unitIso.inv ≫ fromHeart.map u := by
  change unitIso.homCongr (Iso.refl _) (arrows h u) = _
  rw [Iso.homCongr_apply,arrows_apply,Iso.refl_hom,Category.comp_id]

abbrev star (X : A) (p : ℕ) := (ihom (D₀ X)).obj (D₀ (Adic p))

def value (hp : 2 ≤ p) (X : A) : (X ⟶ Adic p) ≃ (I ⟶ star X p) :=
  ((arrows (completion_solid (w := fixedBase p) (fun _ => hp))).trans
    ((ρ_ (D₀ X)).symm.homCongr (Iso.refl _))).trans
      ((solidAdjunction _).homEquiv _ _)

lemma value_apply (hp : 2 ≤ p) (f : X ⟶ Adic p) :
    value hp X f = (solidAdjunction _).homEquiv I _
      ((ρ_ (D₀ X)).hom ≫ fromHeart.map f) := by
  unfold value
  rw [Equiv.trans_apply,Equiv.trans_apply,Iso.homCongr_apply,arrows_apply,Iso.refl_hom,
    Category.comp_id,Iso.symm_inv]

lemma value_comp (hp : 2 ≤ p) (u : X ⟶ Y) (f : Y ⟶ Adic p) :
    value hp X (u ≫ f) = value hp Y f ≫ premap (fromHeart.map u) _ := by
  rw [value_apply,value_apply,← premap_spec,← Category.assoc (fromHeart.map u ▷ I),
    rightUnitor_naturality,Category.assoc,fromHeart.map_comp]

def takeUnit (Y : DSolid) : (ihom (D₀ P₀)).obj Y ⟶ Y :=
  (λ_ _).inv ≫ (unitIso.inv ▷ _) ≫ (solidAdjunction _).counit.app _

lemma take_spec {V Y : DSolid} (f : D₀ P₀ ⊗ V ⟶ Y) :
    (solidAdjunction _).homEquiv _ _ f ≫ takeUnit Y =
      (λ_ V).inv ≫ (unitIso.inv ▷ V) ≫ f := by
  let w := (solidAdjunction _).homEquiv _ _ f
  have e : D₀ P₀ ◁ w ≫ (solidAdjunction _).counit.app Y = f :=
    ((solidAdjunction _).homEquiv_counit _ _ w).symm.trans (Equiv.symm_apply_apply _ _)
  change w ≫ _ = _
  rw [takeUnit,← Category.assoc,leftUnitor_inv_naturality,Category.assoc,
    ← Category.assoc (I ◁ w),whisker_exchange,Category.assoc,e]

lemma take_iso (Y : DSolid) : IsIso (takeUnit Y) := by
  apply (isIso_iff_yoneda_map_bijective _).mpr
  intro V
  rw [← Function.Bijective.of_comp_iff _ ((solidAdjunction (D₀ P₀)).homEquiv V Y).bijective]
  let e : V ≅ D₀ P₀ ⊗ V := (λ_ V).symm ≪≫ (unitIso.symm ⊗ᵢ Iso.refl V)
  convert (e.symm.homCongr (Iso.refl Y)).bijective using 1
  funext f
  rw [Iso.homCongr_apply,Iso.refl_hom,Category.comp_id,Iso.symm_inv,Iso.trans_hom,
    Iso.symm_hom,tensorIso_hom,Iso.refl_hom,tensorHom_id,Category.assoc]
  exact take_spec f

end CondensedApex.Corona
