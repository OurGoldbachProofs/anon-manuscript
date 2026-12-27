import ListEdgeColoringPfaffianAndBurnsideSystems.LecConvolutionSkew
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Convolution

variable {K : Type} [Field K] [DecidableEq K] [CharP K 2]

/-- A counterexample to replacing augmentation zero by skewness in
characteristic two. The distinguished difference is nonzero, so even the
diagonal vanishes. -/
def pulse (a x : K) : K := if x = a then 1 else 0

theorem pulse_skew (a x : K) : pulse a (-x) = -pulse a x := by
  rw [CharTwo.neg_eq, CharTwo.neg_eq]

omit [CharP K 2] in
theorem pulse_diagonal {a : K} (ha : a ≠ 0) (x : K) : matrix (pulse a) x x = 0 := by
  rw [matrix_apply, sub_self, pulse, ite_eq_right (Ne.symm ha)]

variable [Fintype K]

omit [CharP K 2] in
theorem pulse_sum (a : K) : ∑ x, pulse a x = 1 := by
  simp [pulse]

omit [CharP K 2] [Fintype K] in
theorem pulse_matrix (a : K) : matrix (pulse a) = translate K a := by
  ext x y
  rw [matrix_apply, pulse, translate, Matrix.of_apply]
  have he : y - x = a ↔ x + a = y := by
    rw [sub_eq_iff_eq_add, add_comm, eq_comm]
  simp only [he]

theorem pulse_square (a : K) : matrix (pulse a) ^ 2 = 1 := by
  rw [pulse_matrix, pow_two, translate_mul, CharTwo.add_self_eq_zero, translate_zero]

omit [CharP K 2] in
/-- Delete row zero and column a, with the surviving columns in translation
order. The resulting matrix is an identity matrix. -/
theorem pulse_cofactor (a : K) :
    ((matrix (pulse a)).submatrix (fun i : {x : K // x ≠ 0} => i.val)
      (fun i : {x : K // x ≠ 0} => i.val + a)).det = 1 := by
  convert Matrix.det_one (R := K) (n := {x : K // x ≠ 0}) using 2
  ext i j
  rw [pulse_matrix, Matrix.submatrix_apply, translate, Matrix.of_apply, Matrix.one_apply]
  simp [Subtype.val_inj]

end Lec.Convolution
