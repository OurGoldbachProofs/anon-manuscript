import NoetherCalogeroMoserAndBrauerObstructions.NcmFSymmetric
import NoetherCalogeroMoserAndBrauerObstructions.NcmFDegree
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

variable (k : Type*) [Field k] (n : ℕ)

/-- A generating tuple of the right length for any permutation fixed field
is automatically algebraically independent. -/
theorem permFixed_transcendenceBasis (H : Subgroup (Equiv.Perm (Fin n)))
    (z : Fin n → ratField k n)
    (hz : permFixed k n H = IntermediateField.adjoin k (Set.range z)) :
    IsTranscendenceBasis k z := by
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range z)) (ratField k n) := by
    rw [← hz]
    have hpos : 0 < Module.finrank (permFixed k n H) (ratField k n) := by
      rw [permFixed_degree]
      exact Nat.card_pos
    let := FiniteDimensional.of_finrank_pos hpos
    exact Algebra.IsAlgebraic.of_finite _ _
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range z)) (ratField k n) :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k z
    (elemVar_independent k n).lift_cardinalMk_le_trdeg

def permFixedEquiv (H : Subgroup (Equiv.Perm (Fin n))) (z : Fin n → ratField k n)
    (hz : permFixed k n H = IntermediateField.adjoin k (Set.range z)) :
    permFixed k n H ≃ₐ[k] ratField k n :=
  (IntermediateField.equivOfEq hz).trans
    (permFixed_transcendenceBasis k n H z hz).1.aevalEquivField.symm

theorem permFixedEquiv_symm_rootVar (H : Subgroup (Equiv.Perm (Fin n)))
    (z : Fin n → ratField k n)
    (hz : permFixed k n H = IntermediateField.adjoin k (Set.range z)) (i : Fin n) :
    ((permFixedEquiv k n H z hz).symm (rootVar k n i) : ratField k n) = z i := by
  change ((permFixed_transcendenceBasis k n H z hz).1.aevalEquivField
    (rootVar k n i) : ratField k n) = _
  rw [rootVar, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
    MvPolynomial.aeval_X]

end

end NoetherCalogeroMoserAndBrauerObstructions
