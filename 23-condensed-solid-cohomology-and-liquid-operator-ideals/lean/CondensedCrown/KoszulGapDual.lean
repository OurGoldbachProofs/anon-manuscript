import CondensedCrown.KoszulBiproduct
import CondensedCrown.KoszulGap
import CondensedCrown.KoszulExternal

/-! Degree zero and degree one at the same non-flat quotient. -/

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

open CategoryTheory.Abelian Opposite
variable {p : ℕ}

def embedded_internal (hp : 2 ≤ p) :
    (ihom (D₀ (embedded p))).obj (target hp) ≅
      target hp ⊞ (D₀ (disc (ZMod p)))⟦(-1:ℤ)⟧ :=
  changeInput (fromHeart.mapIso (embedded_quotient p)) _ ≪≫ split_internal _ _ _ ≪≫
    biprod.mapIso (dualAdic hp) (residue_internal hp ≪≫
      (shiftFunctor DSolid (-1:ℤ)).mapIso (fromHeart.mapIso (residueIso hp)))

def embedded_external (hp : 2 ≤ p) :
    derivedHom (embedded p) (Adic p) ≅
      (singleFunctor AddCommGrpCat.{1} 0).obj (AddCommGrpCat.of (Points (Adic p))) ⊞
      (singleFunctor AddCommGrpCat.{1} 1).obj (AddCommGrpCat.of (ULift.{1} (ZMod p))) :=
  (externalDual (Adic p)).mapIso (embedded_quotient p).symm.op ≪≫
    split_external (Adic p) (residue p) (Adic p) ≪≫
    biprod.mapIso (pure_zero (adic_end hp) (adic_self_ext hp)).single.some
      (pure_one (residue_hom hp) (residue_ext hp) (residue_high hp)).small.some

def embedded_ext (p k : ℕ) :
    Ext.{0} (embedded p) (Adic p) k ≃+
      Ext.{0} (Adic p) (Adic p) k × Ext.{0} (residue p) (Adic p) k :=
  (extSourceIso _ (embedded_quotient p) k).trans Ext.biprodAddEquiv

def embedded_zero (hp : 2 ≤ p) : Ext.{0} (embedded p) (Adic p) 0 ≃+ Points (Adic p) :=
  have := zero_degree (residue_hom hp)
  let _ := uniqueOfSubsingleton (0 : Ext.{0} (residue p) (Adic p) 0)
  (embedded_ext p 0).trans (AddEquiv.prodUnique.trans (Ext.addEquiv₀.trans (adic_end hp)))

def embedded_one (hp : 2 ≤ p) : Ext.{0} (embedded p) (Adic p) 1 ≃+ ZMod p :=
  have := adic_self_ext hp 0
  let _ := uniqueOfSubsingleton (0 : Ext.{0} (Adic p) (Adic p) 1)
  (embedded_ext p 1).trans (AddEquiv.uniqueProd.trans (residue_ext hp))

theorem embedded_high (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (embedded p) (Adic p) (n+2)) :=
  have := adic_self_ext hp (n+1)
  have := residue_high hp n
  (embedded_ext p (n+2)).toEquiv.subsingleton

theorem both_degrees (hp : 2 ≤ p) :
    Nontrivial (Ext.{0} (embedded p) (Adic p) 0) ∧
      Nontrivial (Ext.{0} (embedded p) (Adic p) 1) := by
  have : Fact (1 < p) := ⟨hp⟩
  have nz : Nontrivial (ZMod p) := inferInstance
  have nk := (pointDiscrete (ZMod p)).surjective.nontrivial
  have nr : Nontrivial (Points (residue p)) :=
    (transportHom (Iso.refl _) (residueIso hp)).surjective.nontrivial
  have na : Nontrivial (Adic p ⟶ Adic p) := (reduction_onto hp).nontrivial
  have nh : Nontrivial (Points (Adic p)) := (adic_end hp).injective.nontrivial
  exact ⟨(embedded_zero hp).surjective.nontrivial,(embedded_one hp).surjective.nontrivial⟩

end CondensedCrown.Weierstrass
