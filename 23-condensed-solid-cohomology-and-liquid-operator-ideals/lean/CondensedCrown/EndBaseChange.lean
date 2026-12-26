import CondensedCrown.EndFlat
import CondensedFrontier.SquareOff
import CondensedApex.Disjoint
import CondensedDeepExt.CrtLocalColimit

/-! The derived solid tensor with the local field belongs to the heart. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Tensor
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
attribute [local instance] HasDerivedCategory.standard
variable {p : ℕ}

abbrev tensorZero (p : ℕ) : A ⥤ A := Solid.coeff (D₀ (corona p)) 0

abbrev fractionObject (p : ℕ) : A := (tensorZero p).obj (LocalField p)

abbrev fieldTensor (p : ℕ) : DSolid := D₀ (corona p) ⊗ D₀ (LocalField p)

def simpleFiber (hp : 2 ≤ p) : D₀ (corona p) ⊗ D₀ (Adic p) ≅
    heart (corona p) (corona_solid hp) :=
  CondensedApex.Local.corona_absorb hp ≪≫ reflectIso _ (corona_solid hp)

def baseFiber (hp : 2 ≤ p) : (tensorZero p).obj (Adic p) ≅ corona p :=
  (embedSolid ⋙ homologyFunctor A 0).mapIso (simpleFiber hp) ≪≫
    (singleFunctorCompHomologyFunctorIso A 0).app _

lemma base_clean (hp : 2 ≤ p) : Clean (D₀ (corona p)) (Adic p) := by
  intro j hj
  apply IsZero.of_iso _ ((embedSolid ⋙ homologyFunctor A j).mapIso (simpleFiber hp))
  let X := (singleFunctor A 0).obj (corona p)
  rcases lt_or_gt_of_ne hj with hn|hn
  · exact (isGE_iff X 0).mp inferInstance j hn
  · exact (isLE_iff X 0).mp inferInstance j hn

theorem field_clean [Fact p.Prime] : Clean (D₀ (corona p)) (LocalField p) := by
  have hp := (Fact.out : p.Prime).two_le
  have := quotient_flat p
  have := coeff_preserves (J := ℕ) (corona p)
  exact clean_colimit (D₀ (corona p)) (Crt.localDiagram p (fixedBase p)) _
    (Crt.localIsColimit hp) (fun _ => base_clean hp) (coeff_sums _) (coeff_positive _)

lemma fraction_solid (p : ℕ) : IsLightSolid (fractionObject p) :=
  (isDerivedLightSolid_iff_homology _).mp (fieldTensor p).property 0

def fieldHeart (p : ℕ) [Fact p.Prime] : fieldTensor p ≅ D₀ (fractionObject p) :=
  atHeart _ (fraction_solid p) field_clean (Iso.refl _)

end CondensedCrown.Corona
