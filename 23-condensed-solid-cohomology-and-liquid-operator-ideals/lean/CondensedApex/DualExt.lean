import CondensedApex.FieldDual
import CondensedApex.Coordinates
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Field
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard
local notation "I" => (𝟙_ DSolid)
local notation "P₀" => LiquidNullSequence.Free Point
variable {p : ℕ} {X Y : A}
open CategoryTheory.Abelian CondensedFrontier.Tensor CondensedApex.Corona

/-- Taking sections of an internal dual, before imposing concentration. -/
def compare (hx : IsLightSolid X) (hy : IsLightSolid Y) (n : ℕ) :
    Ext.{0} X Y n ≃ (I ⟶ ((ihom (D₀ X)).obj (D₀ Y))⟦(n:ℤ)⟧) :=
  let e := (derivedLightSolidProperty ℤ).fullyFaithfulι.homEquiv
    (X := C X hx) (Y := (C Y hy)⟦(n:ℤ)⟧)
  let t := e.trans ((Iso.refl _).homCongr ((embedSolid.commShiftIso (n:ℤ)).app _))
  let g := (reflectIso X hx).symm.homCongr
    ((shiftFunctor DSolid (n:ℤ)).mapIso (reflectIso Y hy).symm)
  let a := (ρ_ (D₀ X)).symm.homCongr (Iso.refl ((D₀ Y)⟦(n:ℤ)⟧))
  let b := (solidAdjunction (D₀ X)).homEquiv I ((D₀ Y)⟦(n:ℤ)⟧)
  let c := (Iso.refl I).homCongr (outputShift (D₀ X) (D₀ Y) (n:ℤ))
  ((((Ext.homEquiv.trans t.symm).trans g).trans a).trans b).trans c

def identify (hx : IsLightSolid X) (hy : IsLightSolid Y)
    {W : A} (hw : IsLightSolid W) (e : (ihom (D₀ X)).obj (D₀ Y) ≅ D₀ W) (n : ℕ) :
    Ext.{0} X Y n ≃ Ext.{0} (disc ℤ) W n :=
  let a := changeInput (fromHeart.mapIso unitDiscrete.symm) (D₀ W) ≪≫ dualBase _
  let b := (shiftFunctor DSolid (n:ℤ)).mapIso (e ≪≫ a.symm)
  ((compare hx hy n).trans ((Iso.refl I).homCongr b)).trans
    (compare (disc_solid ℤ) hw n).symm

lemma series_field_high (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (series p) (LocalField p) (n+1)) :=
  have := integerExt (rational p) n
  (identify (series_solid hp) (field_solid p hp) (rational_solid hp)
    (series_field hp) (n+1)).injective.subsingleton

def vector_ext (hp : 2 ≤ p) (n : ℕ) :
    Ext.{0} (rational p) (LocalField p) n ≃ Ext.{0} (integral p) (LocalField p) n :=
  ((compare (rational_solid hp) (field_solid p hp) n).trans
    ((Iso.refl _).homCongr ((shiftFunctor DSolid (n:ℤ)).mapIso (vector_dual hp)))).trans
    (compare (integral_solid hp) (field_solid p hp) n).symm

end CondensedApex.Field
