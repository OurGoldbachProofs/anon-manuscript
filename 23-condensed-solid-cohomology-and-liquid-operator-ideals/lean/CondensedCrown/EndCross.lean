import CondensedZenith.EndRing
import CondensedFrontier.Separation

/-! Coprime quotient objects are derived orthogonal in both categories. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
variable {p q : ℕ}

def multiplication (q : ℕ) : 𝟭 A ⟶ 𝟭 A where
  app X := q • 𝟙 X
  naturality _ _ f := by
    change f ≫ (q • 𝟙 _) = (q • 𝟙 _) ≫ f
    rw [Preadditive.comp_nsmul,Preadditive.nsmul_comp,Category.id_comp,Category.comp_id]

lemma scalar_unit (hp : 2 ≤ p) (hc : Nat.Coprime q p) : IsIso (q • 𝟙 (corona p)) := by
  have h := (short_quotient (integral_mono hp)).map_of_exact (𝟭 A)
  have u := adic_coprime_iso hp hc
  exact @transfer (𝟭 A) (𝟭 A) _ _ (multiplication q) _ ⟨h.exact,h.epi_g⟩
    ⟨h.exact,h.epi_g⟩ (functor_scalar Null _ u) (functor_scalar powerFunctor _ u)

theorem orthogonal_quotients (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) :
    NullExt (corona p) (corona q) :=
  orthogonal (quotient_complete hq) (scalar_unit hp hc.symm)

theorem external_cross (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    IsZero (derivedHom (corona p) (corona q)) :=
  (orthogonal_quotients hp.two_le hq.two_le ((Nat.coprime_primes hp hq).mpr hne)).vanishes

lemma internal_coprime (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) :
    IsZero (dual q (corona p)) := by
  apply generated
  intro n
  have := no_maps (corona_solid hp) (null_solid hq) n (fun m _ =>
    orthogonal (null_complete (quotient_complete hq)) (scalar_unit hp hc.symm) m)
  let e := ((shiftFunctor DSolid (-n)).mapIso (reflectIso _ (corona_solid hp))).homCongr
    (reflectIso _ (null_solid hq))
  exact (((back n _ _).symm.trans (powerAdjoint hq (corona p) n)).trans e).injective.subsingleton

theorem internal_cross (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    IsZero ((ihom (atQ hp.two_le)).obj (atQ hq.two_le)) :=
  (internal_coprime hp.two_le hq.two_le ((Nat.coprime_primes hp hq).mpr hne)).of_iso
    (changeInput (reflectIso _ _).symm _ ≪≫ (ihom _).mapIso (reflectIso _ _).symm)

end CondensedCrown.Corona
