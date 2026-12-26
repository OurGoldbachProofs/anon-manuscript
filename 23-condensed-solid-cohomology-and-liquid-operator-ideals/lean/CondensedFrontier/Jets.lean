import CondensedFrontier.Truncate
import CondensedFrontier.ResidueDual

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {p : ℕ}

def layersExt (p k n : ℕ) :
    Ext.{0} (jet p k) (Adic p) n ≃+ (Fin k → Ext.{0} (residue p) (Adic p) n) :=
  Ext.biproductAddEquiv (biproduct.isBilimit (layers p k)) _ _

def jet_ext (hp : 2 ≤ p) (k : ℕ) :
    Ext.{0} (jet p k) (Adic p) 1 ≃+ (Fin k → ZMod p) :=
  (layersExt p k 1).trans (AddEquiv.piCongrRight fun _ => residue_ext hp)

theorem jet_hom (hp : 2 ≤ p) (k : ℕ) : Subsingleton (jet p k ⟶ Adic p) := by
  have := residue_hom hp
  exact ⟨fun a b => biproduct.hom_ext' a b fun _ => this.elim _ _⟩

theorem jet_high (hp : 2 ≤ p) (k n : ℕ) :
    Subsingleton (Ext.{0} (jet p k) (Adic p) (n+2)) := by
  have := residue_high hp n
  exact (layersExt p k (n+2)).toEquiv.subsingleton

theorem jet_derived (hp : 2 ≤ p) (k : ℕ) :
    SingleHom (jet p k) (Adic p) 1 (ULift.{1} (Fin k → ZMod p)) :=
  (pure_one (jet_hom hp k) (jet_ext hp k) (jet_high hp k)).small

theorem special_derived (hp : 2 ≤ p) :
    SingleHom (cokernel (specialMap p)) (Adic p) 0 (Points (Adic p)) :=
  let e := specialization hp
  let t : (cokernel (specialMap p) ⟶ Adic p) ≃+ (Adic p ⟶ Adic p) :=
    { toFun := fun g => e.inv ≫ g
      invFun := fun g => e.hom ≫ g
      left_inv := fun g => e.hom_inv_id_assoc g
      right_inv := fun g => e.inv_hom_id_assoc g
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
  (pure_zero (t.trans (adic_end hp)) (special_ext hp)).single

end CondensedFrontier
