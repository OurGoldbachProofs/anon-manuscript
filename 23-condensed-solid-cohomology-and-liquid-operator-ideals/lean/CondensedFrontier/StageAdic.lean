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

/-- The power of a quotient with a two-term presentation by integer powers
coincides with its derived solid tensor with the free power. -/
def presentedPower {d : ProdZ ⟶ ProdZ} (hd : Mono d) (hx : IsLightSolid (cokernel d)) :
    D₀ (cokernel d) ⊗ D₀ ProdZ ≅ D₀ (productSpace (cokernel d)) := by
  let e := scalarIso _ hx
  let F := Solid.coeff (D₀ (cokernel d)) 0
  let φ : F.obj ProdZ ⟶ productSpace (cokernel d) := assemble (entries _ e (𝟙 _))
  have : IsIso φ := by
    apply (isIso_iff_yoneda_map_bijective _).mpr
    intro V
    let v := projections V (cokernel d)
    rw [← Function.Bijective.of_comp_iff' v.bijective]
    have he : v ∘ (fun f : V ⟶ F.obj ProdZ => f ≫ φ) = entries V e := by
      funext f i
      change (f ≫ φ) ≫ coord _ i = _
      simp only [φ,Category.assoc,assemble_coord,entries,reads,Category.id_comp]
    rw [he]
    exact entries_bijective (presented_reads hd) V e
  exact atHeart _ (isLightSolid_pi_nat _ fun _ => hx)
    (fun _ hn => off_zero hx hn) (asIso φ)

abbrev diagonalQuotient (p : ℕ) := CondensedDeep.Circle (fixedBase p)

lemma series_zero (hp : 2 ≤ p) :
    IsZero (D₀ (series p) ⊗ D₀ (diagonalQuotient p)) :=
  (disjoint_tensor (adic_zero hp) (D₀ ProdZ)).of_iso
    ((seriesTensor hp).symm ⊗ᵢ Iso.refl _)

lemma expand_diagonal (hp : 2 ≤ p) {X : A} (h : IsZero (D₀ X ⊗ D₀ (diagonalQuotient p))) :
    IsIso (D₀ X ◁ fromHeart.map (powerFunctor.map (diagonal (fixedBase p)))) := by
  let e := presentedPower (tower_mono (w := fixedBase p) (fun _ => hp))
    (circle_solid (fun _ => hp))
  apply (covanish _ ((diagonal_sequence (w := fixedBase p)
    (fun _ => hp)).map_of_exact powerFunctor)).mp
  exact ((tensorRight (D₀ ProdZ)).map_isZero h).of_iso
    ((Iso.refl _ ⊗ᵢ e.symm) ≪≫ (α_ _ _ _).symm)

theorem stage_off (hp : 2 ≤ p) (j : ℤ) (hj : j ≠ 0) :
    IsZero ((Solid.coeff (D₀ (series p)) j).obj (series p)) := by
  let φ := D₀ (series p) ◁ fromHeart.map (powerFunctor.map (diagonal (fixedBase p)))
  have : IsIso φ := expand_diagonal hp (series_zero hp)
  exact (off_zero (series_solid hp) hj).of_iso
    ((embedSolid ⋙ homologyFunctor A j).mapIso (asIso φ).symm)

end CondensedFrontier.Tensor
