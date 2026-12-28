import NoetherCalogeroMoserAndBrauerObstructions.NcmCGeneration
import NoetherCalogeroMoserAndBrauerObstructions.NcmCProjector

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open IntermediateField

variable {n : ℕ} [NeZero n] {k E : Type*} [Field k] [Field E] [Algebra k E]

theorem simpleAlgebraic (K : IntermediateField k E) {u : E} (hu : IsIntegral K u)
    (h : K⟮u⟯ = ⊤) : Algebra.IsAlgebraic K E := by
  have h' := isAlgebraic_adjoin_simple hu
  rw [h] at h'
  refine ⟨fun x => ?_⟩
  have hi := Algebra.IsAlgebraic.isAlgebraic (R := ↥K) (⟨x,mem_top⟩ : (⊤ : IntermediateField K E))
  exact hi.algHom (topEquiv.toAlgHom)

theorem independentParameters {a : k} (ha : IsPrimitiveRoot a n) (x : Fin n → E)
    (hx : AlgebraicIndependent k x) (hg : adjoin k (Set.range x) = ⊤) :
    AlgebraicIndependent k (parameters (frequency (algebraMap k E a) x)) := by
  let y := frequency (algebraMap k E a) x
  let K := adjoin k (Set.range (parameters y))
  have hi : Algebra.IsAlgebraic K E :=
    simpleAlgebraic K (integralPower (firstPowerMem y))
      (generateOverParameters ha x hx.linearIndependent hg)
  have he : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (parameters y))) E :=
    ⟨fun v => isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic (R := ↥K) v)⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k (parameters y)
    hx.lift_cardinalMk_le_trdeg).1

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
