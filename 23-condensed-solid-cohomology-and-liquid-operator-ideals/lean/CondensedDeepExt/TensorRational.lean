import CondensedDeepExt.TensorIntegral
import CondensedDeepExt.TensorInversion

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

variable {Y : A} {n : ℕ}

lemma scalar_map (h : IsIso (n • 𝟙 Y)) : IsIso (n • 𝟙 (D₀ Y)) := by
  have e := Functor.map_isIso fromHeart (n • 𝟙 Y)
  rw [Functor.map_nsmul, fromHeart.map_id] at e
  exact e

def scalarCancel (X : DSolid) (h : ∀ n : ℕ, n ≠ 0 → IsIso (n • 𝟙 X)) :
    X ⊗ D₀ (disc ℚ) ≅ X :=
  have := rational_tensor_invert X h
  (asIso (X ◁ fromHeart.map adeleUnit)).symm ≪≫ cancelUnit X

lemma killsTorsion (X : DSolid) (h : ∀ n : ℕ, n ≠ 0 → IsIso (n • 𝟙 X)) :
    IsZero (X ⊗ D₀ (disc RatModInt)) :=
  (covanish X adele_base_exact).mpr (rational_tensor_invert X h)

def absorbsH (X : DSolid) (h : IsZero (X ⊗ D₀ AdelicQuotient)) :
    X ⊗ D₀ ProfiniteIntegers ≅ X :=
  (killThird _ (diagonal_sequence factorial_lower) h).symm ≪≫ cancelUnit _

lemma adele_kill : IsZero (D₀ FiniteAdeles ⊗ D₀ AdelicQuotient) := by
  have z := killsTorsion (D₀ AdelicQuotient) (fun i hi => scalar_map (quotient_mul_iso i hi))
  exact (factorial_zero factorial_lower).of_iso
    ((β_ _ _) ≪≫ (killThird _ adele_exact_h z).symm ≪≫ (β_ _ _))

def rationalCompletion :
    D₀ ProfiniteIntegers ⊗ D₀ (disc ℚ) ≅ D₀ FiniteAdeles :=
  killThird _ adele_exact_q (factorial_zero factorial_lower) ≪≫ β_ _ _ ≪≫
    absorbsH _ adele_kill

def adeleSquare : D₀ FiniteAdeles ⊗ D₀ FiniteAdeles ≅ D₀ FiniteAdeles :=
  (killThird _ adele_exact_q adele_kill).symm ≪≫
    scalarCancel _ (fun i hi => scalar_map (adele_mul_iso i hi))

def quotientAsCokernel : AdelicQuotient ≅ cokernel adeleFromQ := by
  have := adele_exact_q.epi_g
  exact adele_exact_q.exact.gIsCokernel.coconePointUniqueUpToIso
    (colimit.isColimit (parallelPair adeleFromQ 0))

def adeleQuotientSquare : D₀ (cokernel adeleFromQ) ⊗ D₀ (cokernel adeleFromQ) ≅
    (D₀ (cokernel adeleFromQ))⟦(1 : ℤ)⟧ :=
  let e := fromHeart.mapIso quotientAsCokernel
  (e.symm ⊗ᵢ e.symm) ≪≫ solenoidSquare ≪≫ (shiftFunctor DSolid (1 : ℤ)).mapIso e

end CondensedDeepExt.Solid
