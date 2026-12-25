import Char2Symplectic.HermPivot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Hermitian
open Matrix
open scoped Classical

variable {ι K : Type*} [Fintype ι] [Field K]

theorem product_on_invariant (H : Matrix ι ι K) {L : Matrix ι ι K} {X : Set ι}
    (h : ∀ i ∉ X, ∀ j ∈ X, L i j = 0) :
    (H * L).submatrix (Subtype.val : X → ι) (Subtype.val : X → ι) =
      H.submatrix (Subtype.val : X → ι) (Subtype.val : X → ι) *
      L.submatrix (Subtype.val : X → ι) (Subtype.val : X → ι) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ X)]
  apply add_eq_left.mpr
  exact Finset.sum_eq_zero fun k _ => by rw [h _ k.property _ j.property, mul_zero]

variable [DecidableEq ι]

/-- A simultaneous right transformation respecting each tested coordinate space. -/
theorem transport (H : Matrix ι ι K) {L : Matrix ι ι K} (hd : L.det ≠ 0)
    {X : Set ι} (h : ∀ i ∉ X, ∀ j ∈ X, L i j = 0) :
    Feasible (H * L) X ↔ Feasible H X := by
  have hn : Feasible L X := by
    have he := product_on_invariant L⁻¹ h
    rw [nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hd),
      Matrix.submatrix_one _ Subtype.val_injective] at he
    exact Matrix.det_ne_zero_of_left_inverse he.symm
  unfold Feasible at hn ⊢
  rw [product_on_invariant H h, det_mul, mul_ne_zero_iff, and_iff_left hn]

end Char2Symplectic.Hermitian
