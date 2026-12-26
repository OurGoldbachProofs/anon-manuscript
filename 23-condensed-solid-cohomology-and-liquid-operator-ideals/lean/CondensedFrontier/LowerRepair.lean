import CondensedFrontier.LowerSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

open Finset Matrix

lemma corrected (E : Mat) (x : Vec) :
    (1-mass E/4)*lengthV x ≤ lengthV ((1-E*J) *ᵥ x) := by
  have h (i : I) : |(J *ᵥ x) i| ≤ lengthV x/4 := by
    change |∑ j, J i j * x j| ≤ (∑ j, |x j|)/4
    rw [Finset.sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right (inv_bound i j) (abs_nonneg (x j))]
  have hb : lengthV (E *ᵥ J *ᵥ x) ≤ mass E * (lengthV x/4) := by
    unfold mass
    rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    change |∑ j, E i j * (J *ᵥ x) j| ≤ _
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec]
  have hc : lengthV x ≤ lengthV (x-E *ᵥ J *ᵥ x) + lengthV (E *ᵥ J *ᵥ x) := by
    unfold lengthV
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simpa only [Pi.sub_apply,sub_add_cancel] using
      abs_add_le ((x-E *ᵥ J *ᵥ x) i) ((E *ᵥ J *ᵥ x) i)
  linarith only [hb,hc]

lemma repair {E : Mat} (h : mass E < 4) :
    ∃ L : Mat, L*(C-E) = C ∧ (1-E*J)*L = 1 := by
  have hi : IsUnit (1-E*J) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y he
    have ht := corrected E (x-y)
    rw [Matrix.mulVec_sub,he,sub_self] at ht
    have hz : lengthV (0:Vec) = 0 := by simp [lengthV]
    rw [hz] at ht
    have hp : lengthV (x-y) ≤ 0 := nonpos_of_mul_nonpos_right ht (by linarith)
    funext i
    have hv := abs_nonpos_iff.mp ((length_coord (x-y) i).trans hp)
    exact sub_eq_zero.mp hv
  obtain ⟨L,hL⟩ := hi.exists_left_inv
  have hj : J*C = 1 := mul_eq_one_comm.mp CJ
  have he : C-E = (1-E*J)*C := by
    rw [sub_mul,one_mul,Matrix.mul_assoc,hj,mul_one]
  exact ⟨L,by rw [he,← Matrix.mul_assoc,hL,one_mul],mul_eq_one_comm.mp hL⟩

lemma rank_three (x y : I → Vec) (hz : x 3 = 0) (E : Mat)
    (h : (∑ i, vecMulVec (x i) (y i)) = C-E) : 4 ≤ mass E := by
  by_contra! he
  obtain ⟨L,hL,_⟩ := repair he
  let X : Mat := Matrix.of fun i j => x j i
  let Y : Mat := Matrix.of y
  have heq : X*Y = C-E := by
    rw [← h]
    ext i j
    rw [Matrix.sum_apply]
    rfl
  have hq : Y * J * L * X = 1 := by
    rw [← mul_eq_one_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,heq]
    rw [← mul_eq_one_comm,← Matrix.mul_assoc L,hL,CJ]
  have hs := congrArg (fun M : Mat => M 3 3) hq
  change (Y*J*L*X) 3 3 = (1:Mat) 3 3 at hs
  rw [Matrix.mul_apply,Matrix.one_apply] at hs
  simp [X,hz] at hs

lemma repair_price {x y : I → Vec} {E : Mat} (h : (∑ i, vecMulVec (x i) (y i)) = C-E)
    (he : mass E < 4) :
    root (1-mass E/4) * target ≤ ∑ i, root (mass (vecMulVec (x i) (y i))) := by
  obtain ⟨L,hL,hR⟩ := repair he
  have hh : (∑ i, vecMulVec (L *ᵥ x i) (y i)) = C := by
    simp_rw [← Matrix.mul_vecMulVec,← Matrix.mul_sum,h,hL]
  have hn : 0 ≤ 1-mass E/4 := by linarith
  refine (mul_le_mul_of_nonneg_left (square_bound _ _ hh) (root_nn hn)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← root_mul hn (mass_nn _)]
  refine root_mono (mul_nonneg hn (mass_nn _)) ?_
  rw [mass_rank,mass_rank,← mul_assoc]
  have h₁ := corrected E (L *ᵥ x i)
  rw [Matrix.mulVec_mulVec,hR,Matrix.one_mulVec] at h₁
  exact mul_le_mul_of_nonneg_right h₁ (length_nn _)

lemma absorb {E : Mat} {t : ℝ} (ht : 0 ≤ t) (hb : t < 1/2) (hc : mass E ≤ t^3) :
    target-t ≤ root (1-mass E/4) * target := by
  have hp : 0 < target := by norm_num [target]
  have ha : t ≤ target := by unfold target; linarith only [hb]
  have hm : t^3*target ≤ 4*t := by
    unfold target
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hb.le 2) ht,ht]
  have he : 0 ≤ 1-mass E/4 := by linarith only [hc,pow_le_pow_left₀ ht hb.le 3]
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr ha)
    (show target-t ≤ target by linarith only [ht]) 2
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  rw [mul_pow,root_cube he]
  have hj : mass E*target ≤ 4*t := (mul_le_mul_of_nonneg_right hc hp.le).trans hm
  linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg target),
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ha)]

end CondensedFrontier.Lower
