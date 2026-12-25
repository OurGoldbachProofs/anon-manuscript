import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace GraphMatroidExt
open Matrix Finset

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem completeLastBasis (U D : Matrix I I K) (hu : U.det ≠ 0) (hd : D.det ≠ 0) :
    ∃ σ : Equiv.Perm I, ∀ i, (U * D) (σ i) i ≠ 0 := by
  have h : (U*D).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hu hd
  rw [det_apply] at h
  obtain ⟨σ,_,he⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ,fun i hi => ?_⟩
  apply he
  rw [prod_eq_zero (f := fun j => (U*D) (σ j) j) (mem_univ i) hi,smul_zero]

theorem tensorCompletion {J : Type*} (s : Finset J) (normals : J → Matrix I I K)
    (C D : Matrix I I K) (hc : C.det ≠ 0) (hd : D.det ≠ 0)
    (expansion : ∑ j ∈ s, (normals j).det = C.det) :
    ∃ j ∈ s, ∃ σ : Equiv.Perm I, ∀ i, (normals j * D) (σ i) i ≠ 0 := by
  rw [← expansion] at hc
  obtain ⟨j,hj,e⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact ⟨j,hj,completeLastBasis _ _ e hd⟩

end GraphMatroidExt
