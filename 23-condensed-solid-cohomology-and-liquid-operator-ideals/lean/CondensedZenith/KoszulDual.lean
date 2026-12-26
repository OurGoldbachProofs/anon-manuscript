import CondensedZenith.KoszulResidue
import CondensedZenith.KoszulCone

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid CondensedFrontier.Internal DetectionAPI
namespace CondensedZenith.Koszul
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard
variable {p n d e : ℕ}

lemma adic_window_solid (hp : 2 ≤ p) (n : ℕ) : IsLightSolid (block (Adic p) n) :=
  (isLightSolid_shortExact_two_of_three _ (exact_prefix (Adic p) n)).2.1
    (series_solid hp) (series_solid hp)

lemma jet_solid (hp : 2 ≤ p) (n : ℕ) : IsLightSolid (jet p n) :=
  (isLightSolid_shortExact_two_of_three _ (mod_exact hp n)).2.1
    (adic_window_solid hp n) (adic_window_solid hp n)

lemma artin_solid (hp : 2 ≤ p) (d e : ℕ) : IsLightSolid (artin p d e) :=
  isLightSolid_of_iso (jet_solid hp _) (rectangle_jet hp d e).symm

lemma residue_window_solid (hp : 2 ≤ p) (n : ℕ) :
    IsLightSolid (block (disc (ZMod p)) n) :=
  isLightSolid_of_iso (jet_solid hp n) (finiteResidues hp n)

def internal_jet (hp : 2 ≤ p) (n : ℕ) :
    (ihom (D₀ (jet p n))).obj (target hp) ≅ (D₀ (jet p n))⟦(-1:ℤ)⟧ :=
  scalar_duality (p := p) (q := modMap p n) (w := (modSequence p n).zero)
    (mod_exact hp n) (adic_window_solid hp n) (jet_solid hp n) (selfDual hp n)

/-- Dualizing the quotient moves its whole residue rectangle to cohomological degree one. -/
def internal_artin (hp : 2 ≤ p) (d e : ℕ) :
    (ihom (C (artin p d e) (artin_solid hp d e))).obj (target hp) ≅
      (C (block (disc (ZMod p)) (d*e)) (residue_window_solid hp (d*e)))⟦(-1:ℤ)⟧ :=
  changeInput ((reflectIso _ _).symm ≪≫ fromHeart.mapIso (rectangle_jet hp d e)) _ ≪≫
    internal_jet hp (d*e) ≪≫ (shiftFunctor DSolid (-1:ℤ)).mapIso
      (fromHeart.mapIso (finiteResidues hp (d*e)) ≪≫ reflectIso _ _)

end CondensedZenith.Koszul
