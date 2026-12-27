import ListEdgeColoringPfaffianAndBurnsideSystems.LecCirculantPascal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Circulant.Power


variable {n : ℕ} [NeZero n] {R : Type} [CommRing R]

def basisCoeff (w : ZMod n → R) (j k : ℕ) : R :=
  ∑ a, w a * ↑((a.val + 1).choose (j + 1 - k))

def upper (w : ZMod n → R) : Matrix (Fin (n-1)) (Fin (n-1)) R :=
  Matrix.of fun i j => if i ≤ j then basisCoeff w j.val i.val else 0

theorem upper_det (w : ZMod n → R) (hw : ∑ a, w a = 0) :
    (upper w).det = (∑ a : ZMod n, (a.val : R) * w a) ^ (n-1) := by
  have hu : (upper w).IsUpperTriangular := by
    intro i j hij
    exact ite_eq_right (not_le.mpr hij)
  have he (i : Fin (n - 1)) : upper w i i = ∑ a : ZMod n, (a.val : R) * w a := by
    rw [upper,Matrix.of_apply,ite_eq_left le_rfl,basisCoeff]
    simp only [Nat.add_sub_cancel_left, Nat.choose_one_right,Nat.cast_add,Nat.cast_one,
      mul_add,mul_one,Finset.sum_add_distrib,hw,add_zero]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [he]

theorem shifted_binom (w : ZMod n → R) (hw : ∑ a, w a = 0) (x j : ℕ) :
    (∑ a, w a * ↑((x + (a.val+1)).choose (j+1))) =
      ∑ k ∈ Finset.range (j+1), (x.choose k : R) * basisCoeff w j k := by
  simp only [binomial R x _ (j+1), Finset.mul_sum, basisCoeff]
  rw [Finset.sum_comm, Finset.sum_range_succ]
  simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one,← Finset.sum_mul,
    hw,zero_mul,add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem upper_action (w : ZMod n → R) (hw : ∑ a, w a = 0) (i j : Fin (n-1)) :
    (pascal R (n-1) 0 * upper w) i j =
      ∑ a, w a * ↑((i.val + (a.val+1)).choose (j.val+1)) := by
  rw [Matrix.mul_apply,shifted_binom w hw]
  let f (k : ℕ) := if k ≤ j.val then (i.val.choose k : R) * basisCoeff w j.val k else 0
  trans ∑ k : Fin (n-1), f k.val
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [pascal,upper,Matrix.of_apply,f,Fin.le_def,mul_ite,mul_zero,Nat.add_zero]
  rw [Fin.sum_univ_eq_sum_range]
  simp only [f, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

end Lec.Circulant.Power

