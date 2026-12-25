import CondensedDeepExt.TensorAction
import CondensedDeepExt.TensorSequence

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

local notation "U" => ProdZ
abbrev rightDegree (Y : A) :=
  fromHeart ⋙ tensorRight (D₀ Y) ⋙ embedSolid ⋙ homologyFunctor A 0

def column (i : ℕ) : rightDegree U ⟶ rightDegree Z where
  app X := (embedSolid ⋙ homologyFunctor A 0).map
    (D₀ X ◁ fromHeart.map (prodπ i))
  naturality X Y f := by
    let F := embedSolid ⋙ homologyFunctor A 0
    have h := congrArg F.map (whisker_exchange (fromHeart.map f) (fromHeart.map (prodπ i)))
    rw [F.map_comp,F.map_comp] at h
    exact h.symm

instance additive_left (X : DSolid) : (tensorLeft X).Additive := by
  let := (solidLeft X).shift
  have := (solidLeft X).triangulated
  infer_instance

instance additive_right (X : DSolid) : (tensorRight X).Additive := by
  let := (solidRight X).shift
  have := (solidRight X).triangulated
  infer_instance

lemma right_exact {d : U ⟶ U} (hd : Mono d) {Y : A} (hy : IsLightSolid Y) :
    ((presentation d).map (rightDegree Y)).Exact ∧
    Epi ((presentation d).map (rightDegree Y)).g := by
  let := (solidRight (D₀ Y)).shift
  have := (solidRight (D₀ Y)).triangulated
  let F := Lsolid ⋙ tensorRight (D₀ Y) ⋙ embedSolid
  have ht := F.map_distinguished _ (presentation_exact hd).singleTriangle_distinguished
  refine ⟨HomologySequence.exact₂ _ ht 0, (HomologySequence.exact₃ _ ht 0 1 rfl).epi_f ?_⟩
  have hz : IsZero ((embedSolid ⋙ homologyFunctor A 1).obj (D₀ U ⊗ D₀ Y)) :=
    ((solid_flat ℕ hy 1 one_ne_zero).of_iso
      ((embedSolid ⋙ homologyFunctor A 1).mapIso (powerIso ⊗ᵢ reflectIso Y hy)))
  exact hz.eq_of_tgt _ _

theorem presented_reads {d : U ⟶ U} (hd : Mono d) :
    ReadsAll (coeff (D₀ (cokernel d)) 0) := by
  have iso : IsIso ((stack column).app U) := (stack_iff column U).mpr degree_reads
  apply (stack_iff column (cokernel d)).mp
  exact transfer (stack column) (presentation d)
    (right_exact hd (CondensedAnalytic.LiquidTheory.power_solid ℕ))
    (seq_exact _ (right_exact hd DerivedCondensed.Examples.int_isLightSolid))

end CondensedDeepExt.Solid
