module
public import DualSmaleMeanValue.DsmMultiplicity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
namespace DualSmaleMeanValue

def secondW : ℂ := ⟨-83/100,25/100⟩
def thirdW : ℂ := ⟨-70/100,50/100⟩
def fourthW : ℂ := ⟨29/100,80/100⟩

def tripleSlope : ℂ[X] :=
  (1-X)*(1-C secondW*X)*(1-C thirdW*X)*(1-C fourthW*X)^7

def triplePoly := prim tripleSlope - C ((prim tripleSlope).eval 0)

lemma triple_der : triplePoly.derivative = tripleSlope := by
  rw [triplePoly,map_sub,derivative_C,sub_zero]
  exact DFunLike.congr_fun (LinearMap.exists_rightInverse_of_surjective derivative
    (LinearMap.range_eq_top.mpr primitives)).choose_spec _

lemma triple_normal : Normal triplePoly 11 := by
  refine ⟨?_,by simp [triplePoly],by simp [triple_der,tripleSlope]⟩
  have e (u : ℂ) : (1-C u*X : ℂ[X]) ≠ 0 := by
    intro h
    have he := congrArg (eval (0:ℂ)) h
    simp at he
  have hd (u : ℂ) (h : u ≠ 0) : (1-C u*X : ℂ[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt,natDegree_C_mul_X u h]
    simp [natDegree_C_mul_X u h]
  have h := natDegree_derivative (p:=triplePoly)
  rw [triple_der,tripleSlope,show (1-X:ℂ[X]) = 1-C 1*X by simp,
    natDegree_mul (mul_ne_zero (mul_ne_zero (e _) (e _)) (e _)) (pow_ne_zero _ (e _)),
    natDegree_mul (mul_ne_zero (e _) (e _)) (e _),natDegree_mul (e _) (e _),natDegree_pow,
    hd _ (by norm_num [fourthW,Complex.ext_iff] : fourthW ≠ 0),
    hd _ (by norm_num [thirdW,Complex.ext_iff] : thirdW ≠ 0),
    hd _ (by norm_num [secondW,Complex.ext_iff] : secondW ≠ 0),hd _ one_ne_zero] at h
  omega

lemma triple_points (z : ℂ) :
    Crit triplePoly z ↔ z = 1 ∨ z = secondW⁻¹ ∨ z = thirdW⁻¹ ∨ z = fourthW⁻¹ := by
  have ht (w : ℂ) (hn : w ≠ 0) : 1-w*z = 0 ↔ z = w⁻¹ := by
    rw [sub_eq_zero,← mul_inv_cancel₀ hn, mul_right_inj' hn,eq_comm]
  simp only [Crit,triple_der,tripleSlope,eval_mul,eval_sub,eval_one,eval_X,eval_pow,eval_C,
    mul_eq_zero,pow_eq_zero_iff (by decide : 7 ≠ 0),or_assoc,
    ht secondW (by norm_num [secondW,Complex.ext_iff]),
    ht thirdW (by norm_num [thirdW,Complex.ext_iff]),
    ht fourthW (by norm_num [fourthW,Complex.ext_iff]),sub_eq_zero]
  rw [eq_comm (a:=1) (b:=z)]

lemma triple_order :
    ‖(1:ℂ)‖ < ‖secondW⁻¹‖ ∧ ‖secondW⁻¹‖ < ‖thirdW⁻¹‖ ∧ ‖thirdW⁻¹‖ < ‖fourthW⁻¹‖ := by
  have h (a b : ℂ) (ha : 0 < normSq a) (he : normSq a < normSq b) :
      ‖b⁻¹‖ < ‖a⁻¹‖ := by
    rw [norm_inv,norm_inv]
    rw [normSq_eq_norm_sq] at ha
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at he
    exact inv_strictAnti₀ (by nlinarith [norm_nonneg a])
      (by nlinarith [norm_nonneg a,norm_nonneg b])
  refine ⟨by simpa using h secondW 1 (by norm_num [secondW,normSq_apply]) (by norm_num [secondW,normSq_apply]), h thirdW secondW ?_ ?_, h fourthW thirdW ?_ ?_⟩ <;>
    norm_num [secondW,thirdW,fourthW,normSq_apply]

def tripleQ (z : ℂ) :=
  let x := z
  let y := z*secondW
  let t := z*thirdW
  let s := z*fourthW
  (1-x)*(1-y)*(1-t)*block 0 7 s +
  (x*(1-y)*(1-t)+(1-x)*y*(1-t)+(1-x)*(1-y)*t)*block 1 7 s +
  (x*y*(1-t)+x*(1-y)*t+(1-x)*y*t)*block 2 7 s +
  x*y*t*block 3 7 s

lemma triple_value {z : ℂ} (hz : z ≠ 0) : triplePoly.eval z / z = tripleQ z := by
  have e := area_der (triplePoly.comp (C z * X))
  rw [derivative_comp,derivative_C_mul,derivative_X,mul_one,area_scale,triple_der,
    eval_comp,eval_comp,eval_mul,eval_mul,eval_C,eval_C,eval_X,eval_X,mul_one,mul_zero,
    triple_normal.zero,sub_zero] at e
  rw [← e,mul_div_cancel_left₀ _ hz]
  unfold tripleQ block
  dsimp only
  rw [← area_scale,← area_scale,← area_scale,← area_scale,← map_add,← map_add,← map_add]
  congr 1
  simp only [tripleSlope,mul_comp,sub_comp,one_comp,X_comp,C_comp,pow_comp,map_mul,map_add,
    map_sub,map_one]
  ring

set_option maxHeartbeats 4000000 in
lemma triple_gap :
    ‖tripleQ 1‖ < 1/11 ∧ ‖tripleQ secondW⁻¹‖ < 1/11 ∧
    ‖tripleQ thirdW⁻¹‖ < 1/11 ∧ 1/11 < ‖tripleQ fourthW⁻¹‖ := by
  have he (a : ℂ) : ‖a‖ < 1/11 ↔ normSq a < (1/11)^2 := by
    rw [normSq_eq_norm_sq]; constructor <;> intro h <;> nlinarith [norm_nonneg a]
  have ht (a : ℂ) : 1/11 < ‖a‖ ↔ (1/11)^2 < normSq a := by
    rw [normSq_eq_norm_sq]; constructor <;> intro h <;> nlinarith [norm_nonneg a]
  rw [he,he,he,ht]
  simp only [tripleQ,show (7:ℕ) = 0+1+1+1+1+1+1+1 from rfl,block_next,block_zero]
  norm_num [secondW,thirdW,fourthW,normSq_apply,div_re,div_im,inv_re,inv_im,pow_two]

theorem first_three_fail :
    Normal triplePoly 11 ∧
    (∀ z : ℂ, Crit triplePoly z ↔ z = 1 ∨ z = secondW⁻¹ ∨ z = thirdW⁻¹ ∨ z = fourthW⁻¹) ∧
    ‖(1:ℂ)‖ < ‖secondW⁻¹‖ ∧ ‖secondW⁻¹‖ < ‖thirdW⁻¹‖ ∧ ‖thirdW⁻¹‖ < ‖fourthW⁻¹‖ ∧
    ‖triplePoly.eval 1/1‖ < 1/11 ∧ ‖triplePoly.eval secondW⁻¹/secondW⁻¹‖ < 1/11 ∧
    ‖triplePoly.eval thirdW⁻¹/thirdW⁻¹‖ < 1/11 ∧
    1/11 < ‖triplePoly.eval fourthW⁻¹/fourthW⁻¹‖ := by
  obtain ⟨h1,h2,h3⟩ := triple_order
  refine ⟨triple_normal,triple_points,h1,h2,h3,?_⟩
  rw [triple_value one_ne_zero,triple_value (z:=secondW⁻¹)
    (by norm_num [secondW,Complex.ext_iff]),triple_value (z:=thirdW⁻¹)
    (by norm_num [thirdW,Complex.ext_iff]),triple_value (z:=fourthW⁻¹)
    (by norm_num [fourthW,Complex.ext_iff])]
  exact triple_gap

#print axioms triple_der
#print axioms triple_normal
#print axioms triple_points
#print axioms triple_order
#print axioms triple_value
#print axioms triple_gap
#print axioms first_three_fail

end DualSmaleMeanValue
