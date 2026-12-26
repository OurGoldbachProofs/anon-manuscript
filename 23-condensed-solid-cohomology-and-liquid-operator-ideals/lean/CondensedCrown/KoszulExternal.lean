import CondensedDeepExt.HomConcentration

/-! Functoriality of the actual external complex in the source, including
binary biproducts. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open DerivedCategory CondensedDeepExt Opposite
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb
local notation "C" => CochainComplex LightCondAb ℤ
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard
attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

def cochainPre {X Y : C} (V : C) (f : X ⟶ Y) :
    CochainComplex.HomComplex Y V ⟶ CochainComplex.HomComplex X V where
  f n := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun z : Cochain Y V n => (Cochain.ofHom f).comp z (zero_add n))
    (fun _ _ => Cochain.comp_add _ _ _ _))
  comm' n m _ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact fun z => δ_ofHom_comp f z m

def cochainDual (V : C) : Cᵒᵖ ⥤ CochainComplex AddCommGrpCat.{1} ℤ where
  obj X := CochainComplex.HomComplex X.unop V
  map f := cochainPre V f.unop
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact fun z => Cochain.id_comp z
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change (Cochain.ofHom (g.unop ≫ f.unop)).comp z (zero_add n) =
      (Cochain.ofHom g.unop).comp ((Cochain.ofHom f.unop).comp z (zero_add n)) (zero_add n)
    rw [Cochain.ofHom_comp,Cochain.comp_assoc_of_first_is_zero_cochain]

lemma cochainDual_add (V : C) : (cochainDual V).Additive where
  map_add := by
    intro X Y f g
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change (Cochain.ofHom (f.unop + g.unop)).comp z (zero_add n) =
      (Cochain.ofHom f.unop).comp z (zero_add n) + (Cochain.ofHom g.unop).comp z (zero_add n)
    erw [Cochain.ofHom_add,Cochain.add_comp]

def externalDual (Y : A) : Aᵒᵖ ⥤ AbDerived :=
  (CochainComplex.singleFunctor A 0).op ⋙ cochainDual (replacement Y) ⋙ Q

def split_external (X Y Z : A) : derivedHom (X ⊞ Y) Z ≅ derivedHom X Z ⊞ derivedHom Y Z :=
  have := cochainDual_add (replacement Z)
  let F := externalDual Z
  have : F.Additive := by unfold F externalDual; infer_instance
  F.mapIso (biprod.opIso X Y) ≪≫ F.mapBiprod (op X) (op Y)

end CondensedCrown.Weierstrass
