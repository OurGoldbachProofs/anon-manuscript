import CondensedFrontier.InternalSum
import CondensedFrontier.InternalProduct

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI DetectionAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Internal
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory.Pretriangulated
local notation "U" => D₀ ProdZ
variable {p : ℕ}

def assembleDual (hp : 2 ≤ p) : AtSeries hp ⟶ family (target hp) :=
  ((sum_represented (target hp) (AtSeries hp)).2 (read hp)).choose

lemma assemble_proj (hp : 2 ≤ p) (i : ℕ) :
    assembleDual hp ≫ sumProjection (target hp) i = read hp i :=
  congrFun (((sum_represented (target hp) (AtSeries hp)).2 (read hp)).choose_spec) i

lemma assemble_iso (hp : 2 ≤ p) : IsIso (assembleDual hp) := by
  apply iso_test
  intro n
  let g := fun u : U⟦-n⟧ ⟶ family (target hp) => fun i => u ≫ sumProjection (target hp) i
  have hg : Function.Bijective g := sum_represented _ _
  rw [← Function.Bijective.of_comp_iff' hg]
  have he : g ∘ (fun u : U⟦-n⟧ ⟶ AtSeries hp => u ≫ assembleDual hp) =
      (fun u : U⟦-n⟧ ⟶ AtSeries hp => fun i => u ≫ read hp i) := by
    funext u i
    change (u ≫ assembleDual hp) ≫ sumProjection (target hp) i = u ≫ read hp i
    rw [Category.assoc,assemble_proj]
  rw [he]
  exact read_shift hp n

def dualIntegral (hp : 2 ≤ p) : (ihom (D₀ (integral p))).obj (target hp) ≅ AtSeries hp :=
  have := assemble_iso hp
  dualIntegralToSum hp ≪≫ (asIso (assembleDual hp)).symm

def integral_internal (hp : 2 ≤ p) :
    (ihom (C (integral p) (integral_solid hp))).obj (target hp) ≅ AtSeries hp :=
  changeInput (reflectIso _ _).symm _ ≪≫ dualIntegral hp

def series_internal (hp : 2 ≤ p) :
    (ihom (AtSeries hp)).obj (target hp) ≅ C (integral p) (integral_solid hp) :=
  changeInput (reflectIso (series p) (series_solid hp)).symm _ ≪≫ dualSeries hp ≪≫ reflectIso _ _

end CondensedFrontier.Internal
