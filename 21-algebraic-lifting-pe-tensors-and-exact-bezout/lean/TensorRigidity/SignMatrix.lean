import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.SignMatrix
open Matrix Finset

variable {I K : Type} [Field K] [DecidableEq I] [Fintype I]

def signs (K : Type) [Field K] (o : I) : Matrix I I K :=
  of fun i j => 1 - if i ≠ o ∧ i = j then 2 else 0

theorem image (o i : I) (v : I → K) :
    (signs K o *ᵥ v) i = ∑ j, v j - (if i = o then 0 else 2 * v i) := by
  by_cases h : i = o
  · simp [mulVec,dotProduct,signs,h]
  simp [mulVec,dotProduct,signs,h,sub_mul,ite_mul,sum_sub_distrib]

theorem invertible (o : I) (ho : (2:K) ≠ 0) : IsUnit (signs K o) := by
  apply mulVec_injective_iff_isUnit.mp
  intro v w he
  have ht : ∑ j, v j = ∑ j, w j := by
    simpa only [image, ite_true,sub_zero] using congrFun he o
  have hv (i : I) (hi : i ≠ o) : v i = w i := by
    have h := congrFun he i
    rw [image,image,ht,ite_eq_right hi,ite_eq_right hi] at h
    exact mul_left_cancel₀ ho (sub_right_inj.mp h)
  have hsum : ∑ j ∈ univ.erase o, v j = ∑ j ∈ univ.erase o, w j :=
    sum_congr rfl (fun j hj => hv j (mem_erase.mp hj).1)
  rw [← add_sum_erase _ v (mem_univ o), ← add_sum_erase _ w (mem_univ o),hsum] at ht
  exact funext fun i => if hi : i = o then hi.symm ▸ add_right_cancel ht else hv i hi

def encode (o : I) (d : I → K) := signs K o * diagonal d * (signs K o)ᵀ

theorem symmetric (o : I) (d : I → K) : (encode o d).IsSymm := by
  unfold Matrix.IsSymm encode
  rw [transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,mul_assoc]

theorem fixed_diagonal (o : I) (d : I → K) (i : I) :
    encode o d i i = ∑ j, d j := by
  rw [encode, Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [mul_diagonal,transpose_apply,signs,of_apply]
  split <;> ring

theorem rank_formula [DecidableEq K] (o : I) (ho : (2:K) ≠ 0) (d : I → K) :
    (encode o d).rank = #{i | d i ≠ 0} := by
  have h := invertible o ho
  rw [encode,rank_mul_eq_left_of_isUnit_det _ _
    ((isUnit_iff_isUnit_det _).mp ((isUnit_transpose _).mpr h)),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp h),
    rank_diagonal,Fintype.card_subtype]

theorem implication {x y : K} (ho : (2:K) ≠ 0)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    x-y-1 ≠ 0 ↔ (x = 1 → y = 1) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num
  exact ho

end TensorRigidity.SignMatrix
