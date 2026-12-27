import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
variable {k : Type*} [Field k]

theorem two_square (A : Matrix (Fin 2) (Fin 2) k) :
    A * A = (-A.det) • (1 : Matrix (Fin 2) (Fin 2) k) + A.trace • A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem commute_span (A B : Matrix (Fin 2) (Fin 2) k) (hA : A 1 0 ≠ 0)
    (he : A * B = B * A) :
    ∃ x y : k, B = x • (1 : Matrix (Fin 2) (Fin 2) k) + y • A := by
  have h00 := congrArg (fun M => M 0 0) he
  have h10 := congrArg (fun M => M 1 0) he
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  refine ⟨B 0 0 - B 1 0 / A 1 0 * A 0 0, B 1 0 / A 1 0,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA]
  · field_simp
    linear_combination -h00
  · field_simp
    linear_combination -h10

theorem explicit_eigenvector (A : Matrix (Fin 2) (Fin 2) k)
    (r : k) (hr : r ^ 2 = - A.det + A.trace * r) :
    A *ᵥ ![r - A 1 1,A 1 0] = r • ![r - A 1 1,A 1 0] := by
  simp [Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two] at hr
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · linear_combination -hr
  · ring

end SerreUniformitySiegelAndNonSplitCartan
