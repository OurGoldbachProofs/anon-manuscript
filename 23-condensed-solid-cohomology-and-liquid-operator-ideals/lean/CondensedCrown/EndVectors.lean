import CondensedCrown.EndCross
import CondensedApex.AllDegrees

/-! External mixed duals and the internal self-Hom of field-valued null sequences. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
namespace CondensedCrown.Corona
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
variable {p : ℕ}

def mapsFromSeries (hp : 2 ≤ p) :
    (series p ⟶ corona p) ≃+ Points (cZero (corona p)) :=
  (AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun f : series p ⟶ corona p => powerFunctor.map (diagonal (fixedBase p)) ≫ f)
    (fun _ _ => Preadditive.comp_add _ _ _ _ _ _))
    (on_series hp (quotient_complete hp))).trans (nullProbe (corona_solid hp))

def mapsFromIntegral (hp : 2 ≤ p) :
    (integral p ⟶ corona p) ≃+ (ℕ → Points (corona p)) :=
  AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun f : integral p ⟶ corona p => fun i => (basis i ≫ generators p) ≫ f)
    (fun _ _ => funext fun _ => Preadditive.comp_add _ _ _ _ _ _))
    (dense hp (quotient_complete hp))

theorem external_series (hp : 2 ≤ p) :
    SingleHom (series p) (corona p) 0 (Points (cZero (corona p))) :=
  (pure_zero (mapsFromSeries hp) (series_acyclic hp (corona_solid hp) (quotient_complete hp))).single

theorem external_integral (hp : 2 ≤ p) :
    SingleHom (integral p) (corona p) 0 (ℕ → Points (corona p)) :=
  (pure_zero (mapsFromIntegral hp) (integral_acyclic hp (quotient_complete hp))).single

abbrev vectorEnd (p : ℕ) := (ihom (D₀ (rational p))).obj (D₀ (rational p))

def internal_vectors (hp : 2 ≤ p) :
    vectorEnd p ≅ (ihom (D₀ ProdZ)).obj (CondensedApex.Vector.object p) :=
  (ihom _).mapIso (dualPower _ ≪≫ CondensedFrontier.Tensor.nullHeart (field_solid p hp)).symm ≪≫
    dualMixed _ _ _

def external_vectors (hp : 2 ≤ p) (n : ℕ) :
    Ext.{0} (rational p) (rational p) n ≃ Ext.{0} (integral p) (rational p) n :=
  let e := internal_vectors hp ≪≫ CondensedApex.Vector.underlying hp
  ((CondensedApex.Field.compare (rational_solid hp) (rational_solid hp) n).trans
    ((Iso.refl _).homCongr ((shiftFunctor DSolid (n:ℤ)).mapIso e))).trans
    (CondensedApex.Field.compare (integral_solid hp) (rational_solid hp) n).symm

def higher_vectors (hp : 2 ≤ p) (n : ℕ) :
    Ext.{0} (rational p) (rational p) (n+1) ≃
      CondensedApex.Cohomology.classes (Scale.stages hp) (rational p) n :=
  (external_vectors hp (n+1)).trans
    ((CondensedApex.Vector.probe hp (n+1)).symm.trans (CondensedApex.Computed.higher_probe hp n))

def zero_vectors (hp : 2 ≤ p) :
    (rational p ⟶ rational p) ≃ (integral p ⟶ rational p) :=
  (Ext.addEquiv₀.symm.toEquiv.trans (external_vectors hp 0)).trans Ext.addEquiv₀.toEquiv

end CondensedCrown.Corona
