import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic

/-! Rowwise approximation of the identity and leverage scores. -/
noncomputable section
open Module Finset
open scoped RealInnerProductSpace
namespace CondensedAnalytic.OperatorIdeals.C3
variable {n : ℕ}

abbrev H (n : ℕ) := EuclideanSpace ℝ (Fin n)

def basisVec (i : Fin n) : H n := EuclideanSpace.single i 1

lemma basisVec_eval (i j : Fin n) : basisVec i j = if i = j then 1 else 0 := by
  simp [basisVec,EuclideanSpace.single,PiLp.single_apply,eq_comm]

lemma basisVec_inner (i : Fin n) (u : H n) : ⟪basisVec i, u⟫ = u i := by
  simp [basisVec,EuclideanSpace.inner_single_left]

def score (W : Submodule ℝ (H n)) (i : Fin n) : ℝ := ‖W.starProjection (basisVec i)‖ ^ 2

lemma proj_coord (W : Submodule ℝ (H n)) (i : Fin n) (y : W) :
    ⟪y, W.orthogonalProjectionOnto (basisVec i)⟫ = y.val i := by
  change ⟪y.val, W.starProjection (basisVec i)⟫ = _
  have h := Submodule.starProjection_inner_eq_zero (basisVec i) y.val y.property
  rw [inner_sub_left, basisVec_inner] at h
  rw [real_inner_comm]
  exact (sub_eq_zero.mp h).symm

lemma score_sum (W : Submodule ℝ (H n)) : ∑ i, score W i = finrank ℝ W := by
  let b := stdOrthonormalBasis ℝ W
  have he (i : Fin n) : score W i = ∑ k, ‖(b k).val i‖ ^ 2 := by
    change ‖W.orthogonalProjectionOnto (basisVec i)‖ ^ 2 = _
    rw [← b.sum_sq_norm_inner_right]
    simp_rw [proj_coord]
  simp_rw [he]
  rw [sum_comm]
  simp only [← EuclideanSpace.norm_sq_eq, Submodule.norm_coe, OrthonormalBasis.norm_eq_one,
    one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

lemma score_self (W : Submodule ℝ (H n)) (i : Fin n) :
    W.starProjection (basisVec i) i = score W i := by
  have h := Submodule.starProjection_inner_eq_zero (basisVec i) _
    (W.starProjection_apply_mem (basisVec i))
  rw [inner_sub_left,basisVec_inner,real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp h

lemma score_range (W : Submodule ℝ (H n)) (i : Fin n) :
    0 ≤ score W i ∧ score W i ≤ 1 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (basisVec i) W
  rw [← real_inner_self_eq_norm_sq,basisVec_inner,basisVec_eval,ite_eq_left rfl] at h
  exact ⟨sq_nonneg _,h.ge.trans' (le_add_of_nonneg_right (sq_nonneg _))⟩

lemma off_row (W : Submodule ℝ (H n)) (i : Fin n) :
    ∑ j ∈ univ.erase i, |W.starProjection (basisVec i) j| ≤
      Real.sqrt ((n : ℝ)-1) * Real.sqrt (score W i - (score W i)^2) := by
  let u := W.starProjection (basisVec i)
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
  have h := Real.sum_mul_le_sqrt_mul_sqrt (univ.erase i) (fun _ => 1) (fun j => ‖u j‖)
  have he : ∑ j ∈ univ.erase i, ‖u j‖ ^ 2 = score W i - (score W i)^2 := by
    rw [sum_erase_eq_sub (mem_univ i),← EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs,sq_abs]
    exact congrArg (fun x : ℝ => score W i - x^2) (score_self W i)
  rw [he] at h
  simpa only [one_mul,one_pow,sum_const,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_sub hn,Nat.cast_one,Real.norm_eq_abs] using h

theorem row_score (W : Submodule ℝ (H n)) (i : Fin n) (u : H n)
    (hu : u ∈ W) {r : ℝ} (hr : 0 ≤ r) (he : ∀ j, |basisVec i j - u j| ≤ r) :
    1 - score W i ≤ r * ((1 - score W i) +
      Real.sqrt ((n : ℝ)-1) * Real.sqrt (score W i - (score W i)^2)) := by
  let v := basisVec i - W.starProjection (basisVec i)
  have hv : v i = 1 - score W i := by simp [v,basisVec_eval,score_self]
  have heq : ⟪v,basisVec i - u⟫ = 1 - score W i := by
    rw [inner_sub_right,show ⟪v,u⟫ = 0 from Submodule.starProjection_inner_eq_zero _ _ hu,
      sub_zero,real_inner_comm,basisVec_inner,hv]
  have hb : 1 - score W i ≤ r * ∑ j, |v j| := by
    rw [← heq,PiLp.inner_apply,mul_sum]
    apply sum_le_sum
    intro j _
    simp only [Real.inner_apply,PiLp.sub_apply]
    rw [mul_comm]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (he j) (abs_nonneg _)))
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hr
  rw [← add_sum_erase _ _ (mem_univ i),hv,abs_of_nonneg (sub_nonneg.mpr (score_range W i).2)]
  apply add_le_add_right
  apply le_trans _ (off_row W i)
  apply sum_le_sum
  intro j hj
  have hij : i ≠ j := (mem_erase.mp hj).1.symm
  simp [v,basisVec_eval,hij]

end CondensedAnalytic.OperatorIdeals.C3
