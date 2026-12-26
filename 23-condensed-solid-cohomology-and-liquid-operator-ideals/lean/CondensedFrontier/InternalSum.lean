import CondensedFrontier.InternalSeries

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI DetectionAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Internal
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory.Pretriangulated
local notation "U" => D₀ ProdZ
variable {p : ℕ}
variable {X Y V : DSolid}

def rotate (V : DSolid) : tensorLeft V ≅ tensorRight V :=
  NatIso.ofComponents (fun W => β_ V W) (by
    intro X Y f
    exact BraidedCategory.braiding_naturality_right V f)

abbrev funSum (V : DSolid) := fromHeart ⋙ tensorRight V

lemma funSum_preserves (V : DSolid) :
    PreservesColimitsOfShape (Discrete ℕ) (funSum V) := by
  have := single_sums ℕ 0
  have : Lsolid.IsLeftAdjoint := ⟨_,⟨derivedReflection⟩⟩
  have : (tensorLeft V).IsLeftAdjoint := ⟨_,⟨solidAdjunction V⟩⟩
  have := preservesColimitsOfShape_of_natIso (J := Discrete ℕ) (rotate V)
  unfold funSum fromHeart
  infer_instance

abbrev family (Y : DSolid) := (ihom (D₀ integerSum)).obj Y

def restrictEntry (Y : DSolid) (i : ℕ) : family Y ⟶ (ihom (D₀ (disc ℤ))).obj Y :=
  premap (fromHeart.map (summand i)) Y

lemma entry_bijective (Y V : DSolid) :
    Function.Bijective (fun u : V ⟶ family Y => fun i => u ≫ restrictEntry Y i) := by
  have := funSum_preserves V
  exact bij_square _ _ ((solidAdjunction (D₀ integerSum)).homEquiv V Y)
    (Equiv.piCongrRight fun _ => (solidAdjunction (D₀ (disc ℤ))).homEquiv V Y)
    (fun u => funext fun i => premap_spec (fromHeart.map (summand i)) u)
    (sum_coordinates (funSum V) Y)

def sumProjection (Y : DSolid) (i : ℕ) : family Y ⟶ Y :=
  restrictEntry Y i ≫
    (changeInput (fromHeart.mapIso unitDiscrete.symm) Y).hom ≫
      (dualBase Y).hom

lemma sum_represented (Y V : DSolid) :
    Function.Bijective (fun u : V ⟶ family Y => fun i => u ≫ sumProjection Y i) := by
  let e := changeInput (fromHeart.mapIso unitDiscrete.symm) Y ≪≫
    dualBase Y
  apply bij_square _ _ (Equiv.refl _) (Equiv.piCongrRight fun _ =>
    (Iso.refl V).homCongr e) _ (entry_bijective Y V)
  intro u
  funext i
  change (Iso.refl V).homCongr e (u ≫ restrictEntry Y i) = u ≫ sumProjection Y i
  rw [Iso.homCongr_apply,Iso.refl_inv,Category.id_comp,Category.assoc]
  rfl

end CondensedFrontier.Internal
