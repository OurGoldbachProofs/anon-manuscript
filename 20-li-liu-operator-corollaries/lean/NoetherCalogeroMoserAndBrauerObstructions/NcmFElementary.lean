import NoetherCalogeroMoserAndBrauerObstructions.NcmFFractions
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open MvPolynomial

variable (k : Type*) [Field k] (n : ℕ)

/-- Index zero corresponds to the first elementary symmetric polynomial. -/
def elemVar (i : Fin n) : ratField k n :=
  algebraMap _ (ratField k n) (esymm (Fin n) k (i.val + 1))

theorem elemVar_mem (i : Fin n) : elemVar k n i ∈ symField k n :=
  (symmetric_iff_image_mem k n _).mp (esymm_isSymmetric _ _ _)

theorem eval_elemVar (p : MvPolynomial (Fin n) k) :
    aeval (elemVar k n) p =
      algebraMap (MvPolynomial (Fin n) k) (ratField k n) (esymmAlgHom (Fin n) k n p).val := by
  rw [esymmAlgHom_apply]
  exact aeval_algebraMap_apply (ratField k n)
    (fun i : Fin n => esymm (Fin n) k (i.val + 1)) p

theorem elemVar_independent : AlgebraicIndependent k (elemVar k n) := by
  intro p q h
  change aeval (elemVar k n) p = aeval (elemVar k n) q at h
  rw [eval_elemVar, eval_elemVar] at h
  exact (esymmAlgHom_fin_bijective k n).1 (Subtype.ext
    ((IsFractionRing.injective (MvPolynomial (Fin n) k) (ratField k n)) h))

theorem eval_elemVar_mem (p : MvPolynomial (Fin n) k) :
    aeval (elemVar k n) p ∈ IntermediateField.adjoin k (Set.range (elemVar k n)) := by
  let K := IntermediateField.adjoin k (Set.range (elemVar k n))
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact K.algebraMap_mem a
  | add _ _ hp hq => rw [map_add]; exact K.add_mem hp hq
  | mul_X _ i hp =>
    rw [map_mul, aeval_X]
    exact K.mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)

theorem symmetric_polynomial_mem (p : MvPolynomial (Fin n) k) (h : p.IsSymmetric) :
    algebraMap _ (ratField k n) p ∈ IntermediateField.adjoin k (Set.range (elemVar k n)) := by
  obtain ⟨q, hq⟩ := esymmAlgHom_fin_surjective k le_rfl
    (⟨p, h⟩ : symmetricSubalgebra (Fin n) k)
  have hmem := eval_elemVar_mem k n q
  rw [eval_elemVar, hq] at hmem
  exact hmem

end

end NoetherCalogeroMoserAndBrauerObstructions
