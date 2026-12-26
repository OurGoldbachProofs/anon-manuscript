import CondensedFrontier.FilteredClean
import CondensedFrontier.Cover
import CondensedFrontier.FlatAdic
import CondensedFrontier.StageAdic

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

open Scale
variable {p : ℕ}

theorem pass_union (hp : Nat.Prime p) (X : A) [PreservesFiniteLimits (tensorLeft X)]
    (h : Clean (D₀ X) (series p)) : Clean (D₀ X) (integral p) := by
  have := coeff_preserves (J := Weight) X
  exact clean_colimit (D₀ X) (stages hp.two_le) _ (Scale.union hp.two_le)
    (fun _ => h) (coeff_sums _) (coeff_positive X)

theorem square_off (hp : Nat.Prime p) : Clean (D₀ (integral p)) (integral p) := by
  have := integral_flat hp
  have := series_flat hp
  have hs := pass_union hp (series p) (stage_off hp.two_le)
  apply pass_union hp
  intro j hj
  exact (hs j hj).of_iso ((embedSolid ⋙ homologyFunctor A j).mapIso
    (β_ (D₀ (integral p)) (D₀ (series p))))

end CondensedFrontier.Tensor
