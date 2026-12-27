module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

open Finset Polynomial

variable {R V E : Type*} [CommRing R] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

lemma lastMinor (A : Matrix V V R) :
    (1 + (X : R[X]) • A.map C).det.coeff (Fintype.card V) = A.det := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors, ← Finset.card_univ,
    Finset.powersetCard_self, Finset.sum_singleton]
  let e : (Finset.univ : Finset V) ≃ V :=
    ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  exact Matrix.det_submatrix_equiv_self e A

/-- Cauchy–Binet in terms of the principal minors of the reversed product. -/
theorem cauchyBinet (A : Matrix V E R) (B : Matrix E V R) :
    (A * B).det = ∑ s ∈ (Finset.univ : Finset E).powersetCard (Fintype.card V),
      ((B * A).submatrix (Subtype.val : s → E) (Subtype.val : s → E)).det := by
  rw [← coeff_det_one_add_X_smul_eq_sum_minors, ← lastMinor, Matrix.map_mul, Matrix.map_mul,
    ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul]

omit [Fintype E] in
theorem gramTerm (A : Matrix V E R) (s : Finset E) (e : V ≃ s) :
    ((Aᵀ * A).submatrix (Subtype.val : s → E) (Subtype.val : s → E)).det =
      (A.submatrix id (Subtype.val ∘ e)).det ^ 2 := by
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.submatrix_submatrix, Matrix.submatrix_mul _ _
    _ (id : V → V) _ Function.bijective_id, Matrix.det_mul, pow_two]
  exact congrArg (· * (A.submatrix id (Subtype.val ∘ e)).det)
    (A.submatrix id (Subtype.val ∘ e)).det_transpose

end Spectral
end StructuralGraphsAndMatroidFlow
