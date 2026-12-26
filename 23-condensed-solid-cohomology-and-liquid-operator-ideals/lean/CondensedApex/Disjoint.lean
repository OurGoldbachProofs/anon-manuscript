import CondensedFrontier.Corona
import CondensedFrontier.StageAdic
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Local
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)

open CondensedDeepExt.Solid CondensedFrontier.Tensor

variable [HasDerivedCategory LightCondAb] {p q : ℕ}

theorem quotient_vanish {W : DSolid} {S : ShortComplex A} (h : S.ShortExact)
    (x : IsZero (W ⊗ D₀ S.X₁)) (y : IsZero (W ⊗ D₀ S.X₂)) :
    IsZero (W ⊗ D₀ S.X₃) :=
  (covanish _ h).mpr (x.isIso y _)

theorem away (hp : 2 ≤ p) {W : DSolid} (h : IsZero (W ⊗ D₀ (Adic p))) :
    IsZero (W ⊗ D₀ (series p)) ∧ IsZero (W ⊗ D₀ (integral p)) ∧
      IsZero (W ⊗ D₀ (corona p)) := by
  have b : IsZero (W ⊗ D₀ (series p)) :=
    ((tensorRight (D₀ ProdZ)).map_isZero h).of_iso
      ((Iso.refl _ ⊗ᵢ (seriesTensor hp).symm) ≪≫ (α_ _ _ _).symm)
  have c : IsZero (W ⊗ D₀ (integral p)) :=
    (scalar_disjoint hp (h.of_iso (β_ _ _))).of_iso (β_ _ _)
  exact ⟨b,c,quotient_vanish (short_quotient (integral_mono hp)) c b⟩

theorem corona_away (hp : 2 ≤ p) {W : DSolid} (h : IsZero (D₀ (Adic p) ⊗ W)) :
    IsZero (D₀ (corona p) ⊗ W) :=
  (away hp (h.of_iso (β_ W _))).2.2.of_iso (β_ _ _)

def corona_absorb (hp : 2 ≤ p) :
    D₀ (corona p) ⊗ D₀ (Adic p) ≅ D₀ (corona p) :=
  (killThird _ (diagonal_sequence (w := fixedBase p) (fun _ => hp))
    (corona_away hp (adic_zero hp))).symm ≪≫ cancelUnit _

def corona_power (hp : 2 ≤ p) :
    D₀ (corona p) ⊗ D₀ (series p) ≅ D₀ (corona p) ⊗ D₀ ProdZ :=
  (Iso.refl _ ⊗ᵢ (seriesTensor hp).symm) ≪≫ (α_ _ _ _).symm ≪≫
    (corona_absorb hp ⊗ᵢ Iso.refl _)

theorem distinct (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    IsZero (D₀ (integral p) ⊗ D₀ (series q)) ∧
    IsZero (D₀ (corona p) ⊗ D₀ (Adic q)) ∧
    IsZero (D₀ (corona p) ⊗ D₀ (corona q)) ∧
    IsZero (D₀ (integral p) ⊗ D₀ (corona q)) := by
  have b := away hq.two_le (integral_cross hp hq h)
  have c := corona_away hp.two_le (distinctPrimes hp hq h)
  exact ⟨b.1,c,(away hq.two_le c).2.2,b.2.2⟩

theorem distinct_heart (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    IsZero (C (integral p) (integral_solid hp.two_le) ⊗ C (series q) (series_solid hq.two_le)) ∧
    IsZero (C (corona p) (corona_solid hp.two_le) ⊗ Hp hq) ∧
    IsZero (C (corona p) (corona_solid hp.two_le) ⊗ C (corona q) (corona_solid hq.two_le)) := by
  obtain ⟨u,v,w,_⟩ := distinct hp hq h
  exact ⟨u.of_iso ((reflectIso _ _).symm ⊗ᵢ (reflectIso _ _).symm),
    v.of_iso ((reflectIso _ _).symm ⊗ᵢ (reflectIso _ _).symm),
    w.of_iso ((reflectIso _ _).symm ⊗ᵢ (reflectIso _ _).symm)⟩

end CondensedApex.Local
