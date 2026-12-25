import CondensedDeepExt.TensorVanish

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory CategoryTheory.Pretriangulated
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep
namespace CondensedDeepExt.Solid
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

def cancelUnit (X : DSolid) : X ⊗ D₀ Z ≅ X :=
  ((Iso.refl _) ⊗ᵢ baseIso) ≪≫ ρ_ X

def killThird (X : DSolid) {S : ShortComplex A} (hs : S.ShortExact)
    (h : IsZero (X ⊗ D₀ S.X₃)) : X ⊗ D₀ S.X₁ ≅ X ⊗ D₀ S.X₂ := by
  have := (covanish X hs).mp h
  exact asIso (X ◁ fromHeart.map S.f)

def killSecond (X : DSolid) {S : ShortComplex A} (hs : S.ShortExact)
    (h : IsZero (X ⊗ D₀ S.X₂)) : X ⊗ D₀ S.X₃ ≅ (X ⊗ D₀ S.X₁)⟦(1 : ℤ)⟧ := by
  let := (solidLeft X).shift
  have := (solidLeft X).triangulated
  let T := (Lsolid ⋙ tensorLeft X).mapTriangle.obj hs.singleTriangle
  have hT : T ∈ distTriang DSolid :=
    (Lsolid ⋙ tensorLeft X).map_distinguished _ hs.singleTriangle_distinguished
  have := (Triangle.isZero₂_iff_isIso₃ T hT).mp h
  exact asIso T.mor₃

def adicSquare {p : ℕ} (hp : 2 ≤ p) :
    D₀ (Adic p) ⊗ D₀ (Adic p) ≅ D₀ (Adic p) :=
  (killThird _ (diagonal_sequence (w := fun _ => p) (fun _ => hp))
    (adic_zero hp)).symm ≪≫ cancelUnit _

def prodSquare :
    D₀ ProfiniteIntegers ⊗ D₀ ProfiniteIntegers ≅ D₀ ProfiniteIntegers :=
  (killThird _ (diagonal_sequence factorial_lower) (factorial_zero factorial_lower)).symm ≪≫
    cancelUnit _

def solenoidSquare :
    D₀ AdelicQuotient ⊗ D₀ AdelicQuotient ≅ (D₀ AdelicQuotient)⟦(1 : ℤ)⟧ :=
  killSecond _ (diagonal_sequence factorial_lower)
    ((factorial_zero factorial_lower).of_iso (β_ _ _)) ≪≫
    (shiftFunctor DSolid (1 : ℤ)).mapIso (cancelUnit _)

theorem distinctPrimes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    IsZero (D₀ (Adic p) ⊗ D₀ (Adic q)) :=
  adic_coprime hq.two_le hp.two_le ((Nat.coprime_primes hq hp).mpr (Ne.symm h))

end CondensedDeepExt.Solid
