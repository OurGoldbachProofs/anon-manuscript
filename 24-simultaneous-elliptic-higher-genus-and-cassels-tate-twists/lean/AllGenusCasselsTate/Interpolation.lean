import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

namespace Interpolation
open Matrix Finset
variable {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]

def shift (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R) : Matrix I I R :=
  of fun i j => A i j + if i ∈ s then (t*u i)*v j else 0

omit [Fintype I] in
lemma add_row (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R)
    (i : I) (hi : i ∉ s) :
    shift A u v (insert i s) t = (shift A u v s t).updateRow i
      (shift A u v s t i + (t*u i) • v) := by
  ext j k
  by_cases h : j = i
  · subst j
    rw [updateRow_self]
    simp [shift,hi]
  rw [updateRow_ne h]
  simp [shift,h]

lemma frozen (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R)
    (i : I) (hi : i ∉ s) :
    ((shift A u v s t).updateRow i v).det = (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show shift A u v ∅ t = A by ext; simp [shift]]
  | @insert j s hj ih =>
    have ne : i ≠ j := fun h => hi (h.symm ▸ mem_insert_self j s)
    have h : i ∉ s := fun e => hi (mem_insert_of_mem e)
    let M := (shift A u v s t).updateRow i v
    have e : (shift A u v (insert j s) t).updateRow i v =
        M.updateRow j (M j + (t*u j) • v) := by
      rw [add_row _ _ _ _ _ _ hj]
      ext k l
      by_cases a : k = j
      · subst k
        simp only [M,updateRow_ne ne.symm,updateRow_self]
      rw [updateRow_ne a]
      by_cases b : k = i
      · subst k
        simp only [M,updateRow_self]
      simp only [M,updateRow_ne a,updateRow_ne b]
    have z : (M.updateRow j v).det = 0 := det_zero_of_row_eq ne (by
      rw [updateRow_ne ne, updateRow_self]
      exact updateRow_self)
    rw [e,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,z,mul_zero,add_zero]
    exact ih h

lemma expansion (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R) :
    (shift A u v s t).det =
      A.det + t * ∑ i ∈ s, u i * (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show shift A u v ∅ t = A by ext; simp [shift]]
    simp
  | @insert i s hi ih =>
    rw [add_row _ _ _ _ _ _ hi,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,
      ih,frozen _ _ _ _ _ _ hi,sum_insert hi]
    ring

theorem one (A : Matrix I I R) (u v : I → R) (t : R) :
    (A + t • vecMulVec u v).det =
      (1-t)*A.det + t*(A + vecMulVec u v).det := by
  have e (a : R) : A + a • vecMulVec u v = shift A u v univ a := by
    ext
    simp [shift,vecMulVec,mul_assoc]
  have h : (A + vecMulVec u v).det =
      A.det + 1 * ∑ i, u i * (A.updateRow i v).det := by
    rw [← expansion A u v univ 1, ← e, one_smul]
  rw [h,e,expansion]
  ring

theorem two [CharP R 2] (A : Matrix I I R) (sym : A.IsSymm) (u v : I → R) (t : R) :
    (A + t • (vecMulVec u v + vecMulVec v u)).det =
      (1-t^2)*A.det + t^2*(A + (vecMulVec u v + vecMulVec v u)).det := by
  have e : (A + vecMulVec u v).det = (A + vecMulVec v u).det := by
    rw [← det_transpose (A + vecMulVec u v),transpose_add,sym.eq]
    congr 2
    ext i j
    exact mul_comm _ _
  rw [smul_add,← add_assoc,one,one,add_right_comm A (t • vecMulVec u v),one,e,
    add_right_comm A (vecMulVec v u), add_assoc]
  have z : (2:R) = 0 := by simpa using CharP.cast_eq_zero R 2
  linear_combination (t^2-t) * (A.det - (A + vecMulVec v u).det) * z

end Interpolation

end AllGenusCasselsTate
