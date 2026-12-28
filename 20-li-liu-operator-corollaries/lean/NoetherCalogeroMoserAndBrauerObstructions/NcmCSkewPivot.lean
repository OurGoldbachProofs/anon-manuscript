import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Skew

open Matrix

variable {F : Type*} [Field F] {n : ℕ}

/-- A one-dimensional Schur complement with the pivot in an arbitrary position. -/
def pivotComplement (B : Matrix (Fin (n+1)) (Fin (n+1)) F) (i : Fin (n+1)) :
    Matrix (Fin n) (Fin n) F :=
  of fun j l => B (i.succAbove j) (i.succAbove l) -
    B (i.succAbove j) i * (B i i)⁻¹ * B i (i.succAbove l)

def pivotPermutation (i : Fin (n+1)) : PUnit.{1} ⊕ Fin n ≃ Fin (n+1) :=
  ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit (Fin n)).symm).trans
    (finSuccEquiv' i).symm

theorem pivotLeft (i : Fin (n+1)) :
    pivotPermutation i (Sum.inl PUnit.unit) = i := finSuccEquiv'_symm_none i

theorem pivotRight (i : Fin (n+1)) (j : Fin n) :
    pivotPermutation i (Sum.inr j) = i.succAbove j := finSuccEquiv'_symm_some i j

theorem detPivot (B : Matrix (Fin (n+1)) (Fin (n+1)) F) (i : Fin (n+1))
    (hi : B i i ≠ 0) :
    B.det = B i i * (pivotComplement B i).det := by
  let D := B.submatrix (pivotPermutation i) (pivotPermutation i)
  have h₁ : D.toBlocks₁₁.det = B i i := by
    rw [det_unique]
    change B (pivotPermutation i (Sum.inl PUnit.unit))
      (pivotPermutation i (Sum.inl PUnit.unit)) = _
    rw [pivotLeft]
  let _ : Invertible D.toBlocks₁₁ :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [h₁]; exact isUnit_iff_ne_zero.mpr hi)).invertible
  have he := det_fromBlocks₁₁ D.toBlocks₁₁ D.toBlocks₁₂ D.toBlocks₂₁ D.toBlocks₂₂
  rw [fromBlocks_toBlocks, h₁, invOf_eq_nonsing_inv, inv_subsingleton] at he
  rw [← det_submatrix_equiv_self (pivotPermutation i), he]
  congr 2
  ext j l
  rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply,
      Fintype.sum_unique, diagonal_apply_eq, Ring.inverse_eq_inv]
  simp only [toBlocks₂₂, toBlocks₁₂, toBlocks₂₁, toBlocks₁₁, D, submatrix_apply,
    pivotRight, show (default : PUnit.{1}) = PUnit.unit by rfl, pivotLeft, pivotComplement,
    of_apply]

end NoetherCalogeroMoserAndBrauerObstructions.Skew
