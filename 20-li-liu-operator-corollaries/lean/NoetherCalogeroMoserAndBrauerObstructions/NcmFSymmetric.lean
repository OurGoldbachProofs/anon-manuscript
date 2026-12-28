import NoetherCalogeroMoserAndBrauerObstructions.NcmFElementary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

variable (k : Type*) [Field k] (n : ℕ)

/-- Fundamental theorem of symmetric functions at the level of fields. -/
theorem symField_eq_adjoin :
    symField k n = IntermediateField.adjoin k (Set.range (elemVar k n)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨p, q, hp, hq, _, rfl⟩ := symmetric_fraction k n x hx
    exact IntermediateField.div_mem _ (symmetric_polynomial_mem k n p hp)
      (symmetric_polynomial_mem k n q hq)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact elemVar_mem k n i

/-- A choice-free rational parametrization of the symmetric fixed field. -/
def symmetricEquiv : symField k n ≃ₐ[k] ratField k n :=
  (IntermediateField.equivOfEq (symField_eq_adjoin k n)).trans
    (elemVar_independent k n).aevalEquivField.symm

theorem symmetricEquiv_symm_rootVar (i : Fin n) :
    ((symmetricEquiv k n).symm (rootVar k n i) : ratField k n) = elemVar k n i := by
  change ((elemVar_independent k n).aevalEquivField (rootVar k n i) : ratField k n) = _
  rw [rootVar, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
    MvPolynomial.aeval_X]

theorem symField_le_iff (K : IntermediateField k (ratField k n)) :
    symField k n ≤ K ↔ ∀ i, elemVar k n i ∈ K := by
  rw [symField_eq_adjoin, IntermediateField.adjoin_le_iff]
  exact Set.range_subset_iff

end

end NoetherCalogeroMoserAndBrauerObstructions
