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

def pairU : ℂ := ⟨0,19/20⟩
def pairV : ℂ := 49/50
def pairSlope : ℂ[X] := (1-X)*(1-C pairV*X)*(1-C pairU*X)^8
def pairPoly := prim pairSlope - C ((prim pairSlope).eval 0)

lemma pair_der : pairPoly.derivative = pairSlope := by
  rw [pairPoly,map_sub,derivative_C,sub_zero]
  exact DFunLike.congr_fun (LinearMap.exists_rightInverse_of_surjective derivative
    (LinearMap.range_eq_top.mpr primitives)).choose_spec _

lemma pair_normal : Normal pairPoly 11 := by
  refine ⟨?_,by simp [pairPoly],by simp [pair_der,pairSlope]⟩
  have e (u : ℂ) : (1-C u*X : ℂ[X]) ≠ 0 := by
    intro h
    have he := congrArg (eval (0:ℂ)) h
    simp at he
  have hu : pairU ≠ 0 := by norm_num [pairU,Complex.ext_iff]
  have hv : pairV ≠ 0 := by norm_num [pairV]
  have hd (u : ℂ) (h : u ≠ 0) : (1-C u*X : ℂ[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt,natDegree_C_mul_X u h]
    simp [natDegree_C_mul_X u h]
  have h := natDegree_derivative (p:=pairPoly)
  rw [pair_der,pairSlope,show (1-X:ℂ[X]) = 1-C 1*X by simp,
    natDegree_mul (mul_ne_zero (e _) (e _)) (pow_ne_zero _ (e _)),
    natDegree_mul (e _) (e _),natDegree_pow,hd _ hu,hd _ hv,hd _ one_ne_zero] at h
  omega

lemma pair_points (z : ℂ) :
    Crit pairPoly z ↔ z = 1 ∨ z = 50/49 ∨ z = (-20/19)*I := by
  have eu : pairU = 19/20*I := by apply Complex.ext <;> norm_num [pairU]
  have h : pairU * ((-20/19)*I) = 1 := by rw [eu]; ring_nf; norm_num
  have v : pairV * (50/49) = 1 := by norm_num [pairV]
  have ht (a b : ℂ) (he : a*b = 1) : 1-a*z = 0 ↔ z = b := by
    have hn : a ≠ 0 := by intro e; simp [e] at he
    rw [sub_eq_zero,← he, mul_right_inj' hn,eq_comm]
  simp only [Crit,pair_der,pairSlope,eval_mul,eval_sub,eval_one,eval_X,eval_pow,eval_C,
    mul_eq_zero, pow_eq_zero_iff (by decide : 8 ≠ 0),ht pairU _ h, ht pairV _ v,
    sub_eq_zero,or_assoc]
  rw [eq_comm (a:=1) (b:=z)]

def pairQ (z : ℂ) := (1-pairV*z-z+pairV*z^2)*block 0 8 (pairU*z) +
    (z+pairV*z-2*pairV*z^2)*block 1 8 (pairU*z) +
    (pairV*z^2)*block 2 8 (pairU*z)

lemma pair_value {z : ℂ} (hz : z ≠ 0) : pairPoly.eval z / z = pairQ z := by
  have e := area_der (pairPoly.comp (C z * X))
  rw [derivative_comp,derivative_C_mul,derivative_X,mul_one,area_scale,pair_der,
    eval_comp,eval_comp,eval_mul,eval_mul,eval_C,eval_C,eval_X,eval_X,mul_one,mul_zero,
    pair_normal.zero,sub_zero] at e
  rw [← e,mul_div_cancel_left₀ _ hz,pairQ,block,block,block,← area_scale,← area_scale,
    ← area_scale,← map_add,← map_add]
  congr 1
  simp only [pairSlope,mul_comp,sub_comp,one_comp,X_comp,C_comp,pow_comp,map_mul,map_add,
    map_sub,map_one,map_pow]
  rw [show C (2:ℂ) = 2 by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]; norm_num]
  ring

set_option maxHeartbeats 2000000 in
lemma pair_gap :
    ‖pairQ 1‖ < 1/11 ∧ ‖pairQ (50/49)‖ < 1/11 ∧
    1/11 < ‖pairQ ((-20/19)*I)‖ := by
  have e (z : ℂ) : pairQ z =
      (1-pairV*z-z+pairV*z^2)*block 0 (0+1+1+1+1+1+1+1+1) (pairU*z) +
      (z+pairV*z-2*pairV*z^2)*block 1 (0+1+1+1+1+1+1+1+1) (pairU*z) +
      (pairV*z^2)*block 2 (0+1+1+1+1+1+1+1+1) (pairU*z) := rfl
  have he (a : ℂ) : ‖a‖ < 1/11 ↔ normSq a < (1/11)^2 := by
    rw [normSq_eq_norm_sq]; constructor <;> intro h <;> nlinarith [norm_nonneg a]
  have ht (a : ℂ) : 1/11 < ‖a‖ ↔ (1/11)^2 < normSq a := by
    rw [normSq_eq_norm_sq]; constructor <;> intro h <;> nlinarith [norm_nonneg a]
  rw [he,he,ht]
  simp only [e,block_next,block_zero]
  norm_num [pairV,pairU,normSq_apply,div_re,div_im,pow_two]

theorem first_two_fail :
    Normal pairPoly 11 ∧
    (∀ z : ℂ, Crit pairPoly z ↔ z = 1 ∨ z = 50/49 ∨ z = (-20/19)*I) ∧
    ‖(1:ℂ)‖ < ‖(50:ℂ)/49‖ ∧ ‖(50:ℂ)/49‖ < ‖((-20:ℂ)/19)*I‖ ∧
    ‖pairPoly.eval 1/1‖ < 1/11 ∧ ‖pairPoly.eval (50/49)/(50/49)‖ < 1/11 ∧
    1/11 < ‖pairPoly.eval ((-20/19)*I)/((-20/19)*I)‖ := by
  refine ⟨pair_normal,pair_points,by norm_num,by norm_num,?_⟩
  rw [pair_value one_ne_zero,pair_value (z:=50/49) (by norm_num),
    pair_value (z:=(-20/19)*I) (by norm_num)]
  exact pair_gap

#print axioms pair_der
#print axioms pair_normal
#print axioms pair_points
#print axioms pair_value
#print axioms pair_gap
#print axioms first_two_fail

end DualSmaleMeanValue
