import Mathlib.LinearAlgebra.Vandermonde

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

/-- Homogeneous Vandermonde with an arbitrary indexing order. There is no
need to divide by the second coordinate, even over a ring with zero divisors. -/
theorem homogeneous {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {n : ℕ}
    (d : I ≃ Fin n) (u z : I → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (z (d.symm i) * u (d.symm j) - z (d.symm j) * u (d.symm i))) =
      ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ i, (z i ^ (n - 1 - (d (σ i)).val) * u i ^ (d (σ i)).val) := by
  let M := Matrix.projVandermonde (u ∘ d.symm) (z ∘ d.symm)
  trans M.det
  · rw [Matrix.det_projVandermonde]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, mul_comm]
  rw [← Matrix.det_submatrix_equiv_self d M, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, M, Matrix.projVandermonde_apply,
    Function.comp_apply, d.symm_apply_apply, Fin.val_rev]
  rw [show n - ((d (σ i)).val + 1) = n - 1 - (d (σ i)).val by omega, mul_comm]

end Lec
