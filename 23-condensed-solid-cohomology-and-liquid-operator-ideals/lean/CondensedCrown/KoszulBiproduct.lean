import CondensedCrown.KoszulMixedDual

/-! Splitting the derived internal dual in the first variable. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
open CondensedZenith.Koszul
open CondensedApex.Corona
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard

open Opposite

def dualTo (W : DSolid) : DSolidᵒᵖ ⥤ DSolid where
  obj X := (ihom X.unop).obj W
  map f := premap f.unop W
  map_id X := by change premap (𝟙 X.unop) W = 𝟙 _; simpa only [one_smul] using pre_scalar X.unop W 1
  map_comp f g := pre_comp g.unop f.unop _

lemma dualTo_add (W : DSolid) : (dualTo W).Additive where
  map_add := by
    intro X Y f g
    change premap (f.unop + g.unop) W = premap f.unop W + premap g.unop W
    have e : (f.unop + g.unop) ▷ (ihom X.unop).obj W =
        f.unop ▷ (ihom X.unop).obj W + g.unop ▷ (ihom X.unop).obj W :=
      (tensorRight ((ihom X.unop).obj W)).map_add
    rw [premap,e,Preadditive.add_comp]
    exact map_add ((solidAdjunction Y.unop).homAddEquiv _ _) _ _

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct
def split_internal (X Y : A) (W : DSolid) :
    (ihom (D₀ (X ⊞ Y))).obj W ≅ (ihom (D₀ X)).obj W ⊞ (ihom (D₀ Y)).obj W := by
  let F := dualTo W
  have : F.Additive := dualTo_add W
  exact F.mapIso ((fromHeart.mapBiprod X Y).symm.op ≪≫ biprod.opIso (D₀ X) (D₀ Y)) ≪≫
    F.mapBiprod (op (D₀ X)) (op (D₀ Y))

end CondensedCrown.Weierstrass
