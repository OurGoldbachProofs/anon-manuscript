import NoetherCalogeroMoserAndBrauerObstructions.NcmCAction
import NoetherCalogeroMoserAndBrauerObstructions.NcmFVandermonde

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

def y (i : Fin n) : ratField k n := rootVar k n i ^ 2

theorem yIndependent : AlgebraicIndependent k (y k n) := by
  let K := adjoin k (Set.range (y k n))
  have ht : adjoin K (Set.range (rootVar k n)) = ⊤ :=
    adjoin_eq_top_of_adjoin_eq_top k (Cyclic.coordinateGenerate k n)
  have hg : ∀ x ∈ Set.range (rootVar k n), IsIntegral K x := by
    rintro _ ⟨i, rfl⟩
    have hm : y k n i ∈ K := subset_adjoin k _ ⟨i,rfl⟩
    exact IsIntegral.of_pow (by decide : 0 < 2)
      (isIntegral_algebraMap (x := (⟨_,hm⟩ : K)))
  have hi := isAlgebraic_adjoin hg
  rw [ht] at hi
  have hf : Algebra.IsAlgebraic K (ratField k n) := by
    refine ⟨fun x => ?_⟩
    have hx := hi.isAlgebraic (⟨x, mem_top⟩ : (⊤ : IntermediateField K (ratField k n)))
    exact hx.algHom topEquiv.toAlgHom
  have ha : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (y k n))) (ratField k n) :=
    isAlgebraic_adjoin_iff_top.mp hf
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k (y k n)
    (Cyclic.independentCoordinate k n).lift_cardinalMk_le_trdeg).1

def substitute : ratField k n →ₐ[k] ratField k n :=
  (adjoin k (Set.range (y k n))).val.comp (yIndependent k n).aevalEquivField.toAlgHom

theorem substitute_root (i : Fin n) :
    substitute k n (rootVar k n i) = y k n i := by
  change ((yIndependent k n).aevalEquivField (rootVar k n i) : ratField k n) = _
  rw [rootVar, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
    MvPolynomial.aeval_X]

def base : IntermediateField k (ratField k n) := (symField k n).map (substitute k n)

theorem baseFormula :
    base k n = adjoin k (Set.range (substitute k n ∘ elemVar k n)) := by
  rw [base, symField_eq_adjoin, adjoin_map, Set.range_comp]

def baseEquiv : base k n ≃ₐ[k] ratField k n :=
  ((symField k n).equivMap (substitute k n)).symm.trans (symmetricEquiv k n)

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
