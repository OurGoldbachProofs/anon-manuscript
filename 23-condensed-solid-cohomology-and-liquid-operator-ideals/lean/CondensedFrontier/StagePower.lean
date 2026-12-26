import CondensedFrontier.TensorSeries
import CondensedFrontier.Grid

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

attribute [local instance] copies_limits copies_colimits power_add
variable {p : ℕ}

omit [HasDerivedCategory LightCondAb] in
lemma grid_iso : IsIso grid := by
  have := grid_epi
  have : Mono grid := by
    constructor
    intro T a b h
    apply Pi.hom_ext
    intro n
    obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair _⟩
    have he := congrArg (fun f => (f ≫ coord ProdZ i) ≫ coord Z j) h
    simp only [Category.assoc,grid,assemble_coord] at he
    exact he
  exact isIso_of_mono_of_epi grid

lemma grid_right_exact {S : ShortComplex A} (hs : S.ShortExact)
    (e : S.X₁ ≅ ProdZ) {Y : A} (hy : IsLightSolid Y) :
    (S.map (rightDegree Y)).Exact ∧ Epi (S.map (rightDegree Y)).g := by
  let := (solidRight (D₀ Y)).shift
  have := (solidRight (D₀ Y)).triangulated
  let F := Lsolid ⋙ tensorRight (D₀ Y) ⋙ embedSolid
  have ht := F.map_distinguished _ hs.singleTriangle_distinguished
  refine ⟨HomologySequence.exact₂ _ ht 0, (HomologySequence.exact₃ _ ht 0 1 rfl).epi_f ?_⟩
  have hz : IsZero ((embedSolid ⋙ homologyFunctor A 1).obj (D₀ S.X₁ ⊗ D₀ Y)) :=
    (off_zero hy one_ne_zero).of_iso
      ((embedSolid ⋙ homologyFunctor A 1).mapIso
        ((fromHeart.mapIso e ⊗ᵢ Iso.refl (D₀ Y)) ≪≫ β_ _ _))
  exact hz.eq_of_tgt _ _

/-- Degree zero of tensoring a countable power of a presented object with the
integer power detects precisely the families of coordinate morphisms. -/
theorem grid_reads {d : ProdZ ⟶ ProdZ} (hd : Mono d) :
    ReadsAll (Solid.coeff (D₀ (productSpace (cokernel d))) 0) := by
  have := grid_iso
  have iso : IsIso ((stack column).app ProdZ) := (stack_iff column ProdZ).mpr degree_reads
  have hi : IsIso ((stack column).app (productSpace ProdZ)) :=
    IsIso.of_isIso_fac_left ((stack column).naturality grid)
  let S := (presentation d).map powerFunctor
  have hs : S.ShortExact := (presentation_exact hd).map_of_exact powerFunctor
  have : IsIso ((stack column).app S.X₁) := hi
  have : IsIso ((stack column).app S.X₂) := hi
  let e : S.X₁ ≅ ProdZ := (asIso grid).symm
  apply (stack_iff column (productSpace (cokernel d))).mp
  exact transfer (stack column) S
    (grid_right_exact hs e (CondensedAnalytic.LiquidTheory.power_solid ℕ))
    (seq_exact _ (grid_right_exact hs e DerivedCondensed.Examples.int_isLightSolid))

end CondensedFrontier.Tensor
