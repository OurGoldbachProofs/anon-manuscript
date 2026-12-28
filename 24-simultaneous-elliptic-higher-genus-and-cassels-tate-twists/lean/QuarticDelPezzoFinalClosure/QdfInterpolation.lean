module
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

namespace Interpolation
variable {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]

def shift (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R) : Matrix I I R :=
  Matrix.of fun i j => A i j + if i ∈ s then (t*u i)*v j else 0

omit [Fintype I] in
lemma add_row (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R)
    (i : I) (hi : i ∉ s) :
    shift A u v (insert i s) t = (shift A u v s t).updateRow i
      (shift A u v s t i + (t*u i) • v) := by
  ext j k
  by_cases h : j = i
  · subst j
    rw [Matrix.updateRow_self]
    simp [shift,hi]
  rw [Matrix.updateRow_ne h]
  simp [shift,h]

lemma frozen (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R)
    (i : I) (hi : i ∉ s) :
    ((shift A u v s t).updateRow i v).det = (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show shift A u v ∅ t = A by ext; simp [shift]]
  | @insert j s hj ih =>
    have ne : i ≠ j := fun h => hi (h.symm ▸ Finset.mem_insert_self j s)
    have h : i ∉ s := fun e => hi (Finset.mem_insert_of_mem e)
    let M := (shift A u v s t).updateRow i v
    have e : (shift A u v (insert j s) t).updateRow i v =
        M.updateRow j (M j + (t*u j) • v) := by
      rw [add_row _ _ _ _ _ _ hj]
      ext k l
      by_cases a : k = j
      · subst k
        simp only [M,Matrix.updateRow_ne ne.symm,Matrix.updateRow_self]
      rw [Matrix.updateRow_ne a]
      by_cases b : k = i
      · subst k
        simp only [M,Matrix.updateRow_self]
      simp only [M,Matrix.updateRow_ne a,Matrix.updateRow_ne b]
    have z : (M.updateRow j v).det = 0 := Matrix.det_zero_of_row_eq ne (by
      rw [Matrix.updateRow_ne ne, Matrix.updateRow_self]
      exact Matrix.updateRow_self)
    rw [e,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,z,mul_zero,add_zero]
    exact ih h

lemma expansion (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R) :
    (shift A u v s t).det =
      A.det + t * ∑ i ∈ s, u i * (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show shift A u v ∅ t = A by ext; simp [shift]]
    simp
  | @insert i s hi ih =>
    rw [add_row _ _ _ _ _ _ hi,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,
      ih,frozen _ _ _ _ _ _ hi,Finset.sum_insert hi]
    ring

theorem one (A : Matrix I I R) (u v : I → R) (t : R) :
    (A + t • Matrix.vecMulVec u v).det =
      (1-t)*A.det + t*(A + Matrix.vecMulVec u v).det := by
  have e (a : R) : A + a • Matrix.vecMulVec u v = shift A u v Finset.univ a := by
    ext
    simp [shift,Matrix.vecMulVec,mul_assoc]
  have h : (A + Matrix.vecMulVec u v).det =
      A.det + 1 * ∑ i, u i * (A.updateRow i v).det := by
    rw [← expansion A u v Finset.univ 1, ← e, one_smul]
  rw [h,e,expansion]
  ring

theorem two [CharP R 2] (A : Matrix I I R) (sym : A.IsSymm) (u v : I → R) (t : R) :
    (A + t • (Matrix.vecMulVec u v + Matrix.vecMulVec v u)).det =
      (1-t^2)*A.det + t^2*(A + (Matrix.vecMulVec u v + Matrix.vecMulVec v u)).det := by
  have e : (A + Matrix.vecMulVec u v).det = (A + Matrix.vecMulVec v u).det := by
    rw [← Matrix.det_transpose (A + Matrix.vecMulVec u v),Matrix.transpose_add,sym.eq]
    congr 2
    ext i j
    exact mul_comm _ _
  rw [smul_add,← add_assoc,one,one,add_right_comm A (t • Matrix.vecMulVec u v),one,e,
    add_right_comm A (Matrix.vecMulVec v u), add_assoc]
  have z : (2:R) = 0 := by simpa using CharP.cast_eq_zero R 2
  linear_combination (t^2-t) * (A.det - (A + Matrix.vecMulVec v u).det) * z

end Interpolation

end Qdf
