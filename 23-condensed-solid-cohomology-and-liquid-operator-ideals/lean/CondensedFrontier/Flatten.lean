import CondensedFrontier.Dual
import GeneratorAPI

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

open SolidDerivedAPI GeneratorAPI DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {X : A} {p : ℕ}

def representNull : (G 0).obj (P ⊗ ProdZ) ≅ ProdZ :=
  (homologyFunctor A 0).mapIso (SolidDerivedAPI.embedSolid.mapIso atGenerator) ≪≫
    (singleFunctorCompHomologyFunctorIso A 0).app _

def collapse (h : IsLightSolid X) : (ProdZ ⟶ cZero X) ≃+ (ProdZ ⟶ X) :=
  let e : (ProdZ ⟶ cZero X) ≃+ (P ⊗ ProdZ ⟶ X) :=
    ((ihom.adjunction (nullSeqQuotientMod ℤ)).homAddEquiv ProdZ X).symm
  let u : ((G 0).obj (P ⊗ ProdZ) ⟶ X) ≃+ (P ⊗ ProdZ ⟶ X) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (fun g => comparison.app (P ⊗ ProdZ) ≫ g)
      (fun _ _ => Preadditive.comp_add _ _ _ _ _ _)) (comparison_local _ _ h)
  (e.trans u.symm).trans (transportHom representNull (Iso.refl X))

def flatten (h : IsLightSolid X) : (ProdZ ⟶ cZero X) ≃+ Points (cZero X) :=
  (collapse h).trans (nullProbe h)

def flattened_integral (hp : 2 ≤ p) : (ProdZ ⟶ integral p) ≃+ Points (integral p) :=
  flatten (completion_solid (w := fixedBase p) (fun _ => hp))

theorem integral_hom (hp : 2 ≤ p) : SingleHom ProdZ (integral p) 0 (Points (integral p)) :=
  (pure_zero (flattened_integral hp) (prod_ext (integral_solid hp))).single

theorem rational_hom (hp : 2 ≤ p) : SingleHom ProdZ (rational p) 0 (Points (rational p)) :=
  (pure_zero (flatten (Solid.field_solid p hp)) (prod_ext (rational_solid hp))).single

end CondensedFrontier
