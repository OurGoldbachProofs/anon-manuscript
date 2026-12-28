import NoetherCalogeroMoserAndBrauerObstructions.NcmCRegularDegree
import NoetherCalogeroMoserAndBrauerObstructions.NcmCLiftFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IntermediateField

variable (L : Type*) [Field L] [Algebra ℚ L]

variable [FiniteDimensional ℚ L] [IsGalois ℚ L]

theorem liftIndependent (e : regularField ℚ 8 ≃ₐ[ℚ] RationalField ℚ 8) :
    AlgebraicIndependent L (liftFamily L e) := by
  have hi : Algebra.IsAlgebraic (adjoin L (Set.range (liftFamily L e)))
      (RationalField L 8) := by
    rw [← liftGenerate]
    exact regularIntegral L
  have he : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range (liftFamily L e)))
      (RationalField L 8) :=
    ⟨fun v => isAlgebraic_adjoin_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (R := ↥(adjoin L (Set.range (liftFamily L e)))) v)⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite L
    (liftFamily L e) (independentCoordinate L 8).lift_cardinalMk_le_trdeg).1

/-- Any rational parametrization over the rationals lifts to a parametrization
over the splitting field that commutes with all coefficient automorphisms. -/
theorem liftRegular (e : regularField ℚ 8 ≃ₐ[ℚ] RationalField ℚ 8) :
    ∃ ψ : RationalField L 8 →ₐ[L] RationalField L 8,
      (∀ v, v ∈ Set.range ψ ↔ v ∈ regularField L 8) ∧
      ∀ τ u, coeffAct L τ (ψ u) = ψ (coeffAct L τ u) := by
  let F := (liftIndependent L e).aevalEquivField
  let K := adjoin L (Set.range (liftFamily L e))
  let ψ := K.val.comp F.toAlgHom
  have hx (i : Fin 8) : ψ (coordinate L 8 i) = liftFamily L e i := by
    change ((liftIndependent L e).aevalEquivField (coordinate L 8 i) : RationalField L 8) = _
    rw [coordinate, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
      MvPolynomial.aeval_X]
  refine ⟨ψ,?_,?_⟩
  · intro v
    rw [liftGenerate L e]
    constructor
    · rintro ⟨u,rfl⟩
      exact (F u).property
    · intro hv
      obtain ⟨u,hu⟩ := F.surjective ⟨v,hv⟩
      exact ⟨u, congrArg Subtype.val hu⟩
  · intro τ u
    let f := (coeffAct L τ).toRingEquiv.toRingHom
    refine rationalExt (f.comp ψ.toRingHom) (ψ.toRingHom.comp f) ?_ ?_ u
    · intro a
      change coeffAct L τ (ψ (algebraMap L (RationalField L 8) a)) =
        ψ (coeffAct L τ (algebraMap L (RationalField L 8) a))
      rw [AlgHom.commutes, coeffAct_scalar, AlgHom.commutes]
    · intro i
      change coeffAct L τ (ψ (coordinate L 8 i)) = ψ (coeffAct L τ (coordinate L 8 i))
      rw [hx, coeffAct_coordinate, hx, liftFamily_fixed]

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
