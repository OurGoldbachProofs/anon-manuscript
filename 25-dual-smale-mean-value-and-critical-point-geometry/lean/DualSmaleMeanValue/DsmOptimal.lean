module
public import DualSmaleMeanValue.DsmMultiplicity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

lemma norm_lt_unit {z : ℂ} (h : normSq z < 1) : ‖z‖ < 1 := by
  rw [normSq_eq_norm_sq] at h
  nlinarith

/-- The counterexamples have the stated multiplicity, including the exact degree. -/
theorem below_witness {k n : ℕ} (hk : 0 < k)
    (hw : ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(((k+n+1:ℕ):ℂ))*block k n w‖ < 1) :
    ∃ P : ℂ[X], Normal P (k+n+1) ∧ Crit P 1 ∧ rootMultiplicity 1 P.derivative = k ∧
      (∀ z : ℂ, Crit P z → z ≠ 1 → 1 < ‖z‖) ∧
      ‖P.eval 1 / 1‖ < 1/((k+n+1:ℕ):ℝ) := by
  obtain ⟨u,hu,hlt,hgap⟩ := hw
  let F := (1-X)^k*(1-C u*X)^n
  let P := prim F - C ((prim F).eval 0)
  have he : P.derivative = F := by
    dsimp only [P]
    rw [map_sub,derivative_C,sub_zero]
    exact DFunLike.congr_fun (LinearMap.exists_rightInverse_of_surjective derivative
      (LinearMap.range_eq_top.mpr primitives)).choose_spec _
  have hf : F.eval 0 = 1 := by simp [F]
  have hfn : F ≠ 0 := by intro e; simp [e] at hf
  have hq : P.eval 1 = block k n u := by rw [show P = _ from rfl,eval_sub,eval_C]; rfl
  have hn : Normal P (k+n+1) := by
    refine ⟨?_,by simp [P],he.symm ▸ hf⟩
    have h := natDegree_derivative (p:=P)
    have hp := left_ne_zero_of_mul hfn
    have hq' := right_ne_zero_of_mul hfn
    rw [he] at h
    dsimp only [F] at h
    rw [natDegree_mul hp hq',natDegree_pow,natDegree_pow,
      natDegree_sub_eq_right_of_natDegree_lt (by simp : (1:ℂ[X]).natDegree < X.natDegree),
      natDegree_sub_eq_right_of_natDegree_lt (by simp [natDegree_C_mul_X u hu]),
      natDegree_C_mul_X u hu,natDegree_X,mul_one,mul_one] at h
    omega
  refine ⟨P,hn,by rw [Crit,he]; simp [F,zero_pow hk.ne'],?_,?_,?_⟩
  · rw [he,rootMultiplicity_mul hfn]
    have h0 : rootMultiplicity 1 ((1-C u*X)^n) = 0 := by
      apply rootMultiplicity_eq_zero
      rw [IsRoot.def, eval_pow,eval_sub,eval_one,eval_mul,eval_C,eval_X,mul_one]
      exact pow_ne_zero _ (sub_ne_zero.mpr (by rintro rfl; simp at hlt))
    rw [h0,add_zero, show (1-X:ℂ[X]) = C (-1)*(X-C 1) by simp,
      mul_pow,← map_pow,rootMultiplicity_C_mul (by simp),rootMultiplicity_X_sub_C_pow]
  · intro z hz hne
    rw [Crit,he] at hz
    simp only [F,eval_mul,eval_pow,eval_sub,eval_C,eval_X,eval_one] at hz
    have h := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne.symm))
    have h1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
    have e : z = u⁻¹ := by rw [← one_mul z,← inv_mul_cancel₀ hu,mul_assoc,← h1,mul_one]
    rw [e,norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hu)).mpr hlt
  · rw [hq,div_one,lt_div_iff₀ (by positivity),mul_comm]
    rwa [norm_mul,Complex.norm_natCast] at hgap

set_option maxHeartbeats 2000000 in
lemma below_11 :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(11:ℂ)*block 2 8 w‖ < 1 := by
  let w : ℂ := ⟨6/100,99/100⟩
  refine ⟨w,by norm_num [w,Complex.ext_iff],?_,?_⟩
  · apply norm_lt_unit
    norm_num [w,normSq_apply]
  · apply norm_lt_unit
    change normSq ((11:ℂ)*block 2 (0+1+1+1+1+1+1+1+1) w) < 1
    simp only [block_next,block_zero]
    norm_num [w,normSq_apply,div_re,div_im]

set_option maxHeartbeats 2000000 in
lemma below_12 :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(12:ℂ)*block 2 9 w‖ < 1 := by
  let w : ℂ := ⟨-2/100,98/100⟩
  refine ⟨w,by norm_num [w,Complex.ext_iff],?_,?_⟩
  · apply norm_lt_unit
    norm_num [w,normSq_apply]
  · apply norm_lt_unit
    change normSq ((12:ℂ)*block 2 (0+1+1+1+1+1+1+1+1+1) w) < 1
    simp only [block_next,block_zero]
    norm_num [w,normSq_apply,div_re,div_im]

set_option maxHeartbeats 2000000 in
lemma below_13 :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(13:ℂ)*block 3 9 w‖ < 1 := by
  let w : ℂ := ⟨-3/100,99/100⟩
  refine ⟨w,by norm_num [w,Complex.ext_iff],?_,?_⟩
  · apply norm_lt_unit
    norm_num [w,normSq_apply]
  · apply norm_lt_unit
    change normSq ((13:ℂ)*block 3 (0+1+1+1+1+1+1+1+1+1) w) < 1
    simp only [block_next,block_zero]
    norm_num [w,normSq_apply,div_re,div_im]

set_option maxHeartbeats 2000000 in
lemma below_14 :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(14:ℂ)*block 3 10 w‖ < 1 := by
  let w : ℂ := ⟨-13/100,99/100⟩
  refine ⟨w,by norm_num [w,Complex.ext_iff],?_,?_⟩
  · apply norm_lt_unit
    norm_num [w,normSq_apply]
  · apply norm_lt_unit
    change normSq ((14:ℂ)*block 3 (0+1+1+1+1+1+1+1+1+1+1) w) < 1
    simp only [block_next,block_zero]
    norm_num [w,normSq_apply,div_re,div_im]

set_option maxHeartbeats 2000000 in
lemma below_15 :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(15:ℂ)*block 3 11 w‖ < 1 := by
  let w : ℂ := ⟨-16/100,94/100⟩
  refine ⟨w,by norm_num [w,Complex.ext_iff],?_,?_⟩
  · apply norm_lt_unit
    norm_num [w,normSq_apply]
  · apply norm_lt_unit
    change normSq ((15:ℂ)*block 3 (0+1+1+1+1+1+1+1+1+1+1+1) w) < 1
    simp only [block_next,block_zero]
    norm_num [w,normSq_apply,div_re,div_im]

set_option maxHeartbeats 2000000 in
lemma below_16 :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(16:ℂ)*block 4 11 w‖ < 1 := by
  let w : ℂ := ⟨-19/100,98/100⟩
  refine ⟨w,by norm_num [w,Complex.ext_iff],?_,?_⟩
  · apply norm_lt_unit
    norm_num [w,normSq_apply]
  · apply norm_lt_unit
    change normSq ((16:ℂ)*block 4 (0+1+1+1+1+1+1+1+1+1+1+1) w) < 1
    simp only [block_next,block_zero]
    norm_num [w,normSq_apply,div_re,div_im]

set_option maxHeartbeats 2000000 in
lemma below_17 :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(17:ℂ)*block 4 12 w‖ < 1 := by
  let w : ℂ := ⟨-24/100,97/100⟩
  refine ⟨w,by norm_num [w,Complex.ext_iff],?_,?_⟩
  · apply norm_lt_unit
    norm_num [w,normSq_apply]
  · apply norm_lt_unit
    change normSq ((17:ℂ)*block 4 (0+1+1+1+1+1+1+1+1+1+1+1+1) w) < 1
    simp only [block_next,block_zero]
    norm_num [w,normSq_apply,div_re,div_im]

set_option maxHeartbeats 2000000 in
lemma below_18 :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(18:ℂ)*block 4 13 w‖ < 1 := by
  let w : ℂ := ⟨-26/100,90/100⟩
  refine ⟨w,by norm_num [w,Complex.ext_iff],?_,?_⟩
  · apply norm_lt_unit
    norm_num [w,normSq_apply]
  · apply norm_lt_unit
    change normSq ((18:ℂ)*block 4 (0+1+1+1+1+1+1+1+1+1+1+1+1+1) w) < 1
    simp only [block_next,block_zero]
    norm_num [w,normSq_apply,div_re,div_im]

set_option maxHeartbeats 2000000 in
lemma below_19 :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(19:ℂ)*block 5 13 w‖ < 1 := by
  let w : ℂ := ⟨-31/100,95/100⟩
  refine ⟨w,by norm_num [w,Complex.ext_iff],?_,?_⟩
  · apply norm_lt_unit
    norm_num [w,normSq_apply]
  · apply norm_lt_unit
    change normSq ((19:ℂ)*block 5 (0+1+1+1+1+1+1+1+1+1+1+1+1+1) w) < 1
    simp only [block_next,block_zero]
    norm_num [w,normSq_apply,div_re,div_im]

set_option maxHeartbeats 2000000 in
lemma below_20 :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖(20:ℂ)*block 5 14 w‖ < 1 := by
  let w : ℂ := ⟨-33/100,92/100⟩
  refine ⟨w,by norm_num [w,Complex.ext_iff],?_,?_⟩
  · apply norm_lt_unit
    norm_num [w,normSq_apply]
  · apply norm_lt_unit
    change normSq ((20:ℂ)*block 5 (0+1+1+1+1+1+1+1+1+1+1+1+1+1+1) w) < 1
    simp only [block_next,block_zero]
    norm_num [w,normSq_apply,div_re,div_im]

#print axioms norm_lt_unit
#print axioms below_witness
#print axioms below_11
#print axioms below_12
#print axioms below_13
#print axioms below_14
#print axioms below_15
#print axioms below_16
#print axioms below_17
#print axioms below_18
#print axioms below_19
#print axioms below_20

end DualSmaleMeanValue
