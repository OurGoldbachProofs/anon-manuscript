import CondensedFrontier.InternalRestrict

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

def changeInput (e : X ≅ Y) (V : DSolid) : (ihom X).obj V ≅ (ihom Y).obj V :=
  (MonoidalClosed.internalHom.mapIso e.symm.op).app V

def dualUnit (X : DSolid) : (ihom (𝟙_ DSolid)).obj X ≅ X :=
  ((solidAdjunction (𝟙_ DSolid)).rightAdjointUniq
    ((Adjunction.id (C := DSolid)).ofNatIsoLeft (leftUnitorNatIso DSolid).symm)).app _

def dualBase (X : DSolid) : (ihom (D₀ Z)).obj X ≅ X :=
  changeInput baseIso X ≪≫ dualUnit X

def dualAdic (hp : 2 ≤ p) : (ihom (D₀ (Adic p))).obj (target hp) ≅ target hp :=
  restrict hp (diagonal_sequence (w := fixedBase p) (fun _ => hp))
    (circle_solid (fun _ => hp)) (local_circle_mul_iso p) ≪≫ dualBase _

def dualPower (X : DSolid) : (ihom U).obj X ≅ RHom.obj X :=
  changeInput powerIso X ≪≫
    ((solidAdjunction _).rightAdjointUniq Tensor.powerAdj).app _

def dualSeries (hp : 2 ≤ p) :
    (ihom (D₀ (series p))).obj (target hp) ≅ D₀ (integral p) :=
  let e := (((solidAdjunction U).comp (solidAdjunction (D₀ (Adic p)))).ofNatIsoLeft
    (tensorLeftTensor _ _).symm)
  let h := completion_solid (w := fixedBase p) (fun _ => hp)
  changeInput (Tensor.seriesTensor hp).symm _ ≪≫
    ((solidAdjunction _).rightAdjointUniq e).app _ ≪≫
      (ihom U).mapIso (dualAdic hp) ≪≫ dualPower _ ≪≫ RHom.mapIso (reflectIso _ h).symm ≪≫
        Tensor.nullHeart h

def dualIntegralToSum (hp : 2 ≤ p) :
    (ihom (D₀ (integral p))).obj (target hp) ≅ (ihom (D₀ integerSum)).obj (target hp) :=
  restrict hp ((diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact Null)
    (isLightSolid_ihom _ _ (circle_solid (w := fixedBase p) (fun _ => hp)))
    (functor_scalar Null _ (local_circle_mul_iso p)) ≪≫
    changeInput (fromHeart.mapIso finiteUnit.symm) _

end CondensedFrontier.Internal
