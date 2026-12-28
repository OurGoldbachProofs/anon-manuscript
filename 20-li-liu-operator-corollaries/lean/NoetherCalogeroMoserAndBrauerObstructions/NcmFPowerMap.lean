import NoetherCalogeroMoserAndBrauerObstructions.NcmFSignedDegree
import NoetherCalogeroMoserAndBrauerObstructions.NcmCTypeD

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Monomial

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (m n : ℕ) [NeZero m]

def powerVar (i : Fin n) := rootVar k n i ^ m

theorem powerRootIntegral (K : IntermediateField k (ratField k n))
    (h : ∀ i, IsIntegral K (powerVar k m n i)) :
    Algebra.IsAlgebraic K (ratField k n) := by
  have ht : adjoin K (Set.range (rootVar k n)) = ⊤ :=
    adjoin_eq_top_of_adjoin_eq_top k (Cyclic.coordinateGenerate k n)
  have hg : ∀ x ∈ Set.range (rootVar k n), IsIntegral K x := by
    rintro _ ⟨i, rfl⟩
    exact IsIntegral.of_pow (NeZero.pos m) (h i)
  have hi := isAlgebraic_adjoin hg
  rw [ht] at hi
  refine ⟨fun x => ?_⟩
  have hx := hi.isAlgebraic (⟨x, mem_top⟩ : (⊤ : IntermediateField K (ratField k n)))
  exact hx.algHom topEquiv.toAlgHom

theorem powerIndependent : AlgebraicIndependent k (powerVar k m n) := by
  let K := adjoin k (Set.range (powerVar k m n))
  have h (i : Fin n) : powerVar k m n i ∈ K := subset_adjoin k _ ⟨i,rfl⟩
  have hi := powerRootIntegral k m n K fun i =>
    isIntegral_algebraMap (x := (⟨_,h i⟩ : K))
  have ha : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (powerVar k m n))) (ratField k n) :=
    isAlgebraic_adjoin_iff_top.mp hi
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k (powerVar k m n)
    (elemVar_independent k n).lift_cardinalMk_le_trdeg).1

def powerMap : ratField k n →ₐ[k] ratField k n :=
  (adjoin k (Set.range (powerVar k m n))).val.comp (powerIndependent k m n).aevalEquivField.toAlgHom

theorem powerMap_root (i : Fin n) : powerMap k m n (rootVar k n i) = powerVar k m n i := by
  change ((powerIndependent k m n).aevalEquivField (rootVar k n i) : ratField k n) = _
  rw [rootVar, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]

def powerBase := (symField k n).map (powerMap k m n)

theorem powerBaseFormula :
    powerBase k m n = adjoin k (Set.range (powerMap k m n ∘ elemVar k n)) := by
  rw [powerBase, symField_eq_adjoin, adjoin_map, Set.range_comp]

end

end NoetherCalogeroMoserAndBrauerObstructions.Monomial
