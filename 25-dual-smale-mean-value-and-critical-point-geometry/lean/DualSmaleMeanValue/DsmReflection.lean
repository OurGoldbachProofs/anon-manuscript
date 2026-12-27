module
public import DualSmaleMeanValue.DsmLines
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

lemma conjugate_block (k n : ℕ) (w : ℂ) : conj (block k n w) = block k n (conj w) := by
  induction n generalizing k with
  | zero => simp [block_zero]
  | succ n ih => rw [block_next,block_next,map_add,map_mul,map_mul,map_sub,map_one,ih,ih]

lemma chord (p : ℂ[X]) (u v : ℂ) :
    v * area (p.comp (C v * X)) - u * area (p.comp (C u * X)) =
    (v-u) * area (p.comp (C u+C (v-u)*X)) := by
  have hp : derivative (prim p) = p :=
    DFunLike.congr_fun (LinearMap.exists_rightInverse_of_surjective derivative
      (LinearMap.range_eq_top.mpr primitives)).choose_spec p
  have h (a : ℂ) := area_der ((prim p).comp (C a * X))
  simp only [derivative_comp,derivative_C_mul,derivative_X,mul_one,area_scale,hp,
    eval_comp,eval_mul,eval_C,eval_X,mul_zero] at h
  have he := area_der ((prim p).comp (C u + C (v-u)*X))
  simp only [derivative_comp,map_add,derivative_C,derivative_C_mul,derivative_X,
    zero_add,mul_one,area_scale,hp,eval_comp,eval_add,eval_mul,eval_C,eval_X,
    mul_zero,add_zero,add_sub_cancel] at he
  rw [h,h,he]
  ring

lemma symmetric_difference (m : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    block m m w - conj w * block m m (conj w) =
    (1-conj w) * (((1-w)*(1-conj w))^m * area (X^m*(1-X)^m)) := by
  have hu : w * conj w = 1 := by rw [Complex.mul_conj,normSq_eq_norm_sq,hw]; norm_num
  let p := (1-X)^m * (1-C w*X)^m
  have h := chord p (conj w) 1
  have e1 : p.comp (C (conj w)*X) = (1-X)^m*(1-C (conj w)*X)^m := by
    unfold p
    rw [mul_comp,pow_comp,pow_comp,sub_comp,sub_comp,one_comp,X_comp,mul_comp,
      C_comp,X_comp,← mul_assoc,← map_mul,hu,map_one,one_mul,mul_comm]
  have e2 : p.comp (C (conj w)+C (1-conj w)*X) =
      C (((1-w)*(1-conj w))^m)*(X^m*(1-X)^m) := by
    have eu : C w * C (conj w) = 1 := by rw [← map_mul,hu,map_one]
    unfold p
    rw [mul_comp,pow_comp,pow_comp,sub_comp,sub_comp,one_comp,X_comp,mul_comp,
      C_comp,X_comp,← mul_pow,map_pow,← mul_pow,← mul_pow]
    congr 1
    rw [map_mul,map_sub,map_sub,map_one,mul_add,eu]
    linear_combination (1-C (conj w))*(1-X)*X * eu
  rw [map_one,one_mul,one_mul,comp_X,e1,e2,area_scale] at h
  exact h

lemma center_relation (m : ℕ) (w : ℂ) :
    (2*((m:ℂ)+1))*block m (m+1) w - 1 =
      ((m:ℂ)+1)*(1-w)*block m m w := by
  let F := (1-X)^(m+1)*(1-C w*X)^(m+1)
  have he : F.derivative =
      C (-((m:ℂ)+1)) * ((1-X)^m*(1-C w*X)^(m+1)) +
      C (-((m:ℂ)+1)*w) * ((1-X)^(m+1)*(1-C w*X)^m) := by
    dsimp only [F]
    rw [derivative_mul,derivative_pow,derivative_pow,map_sub,map_sub,derivative_one,
      derivative_X,derivative_C_mul,derivative_X,Nat.add_sub_cancel,Nat.cast_succ,
      map_mul,map_neg]
    ring
  have h := area_der F
  rw [he,map_add,area_scale,area_scale] at h
  simp only [F,eval_mul,eval_pow,eval_sub,eval_C,eval_one,eval_X,mul_zero,
    sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero,one_pow,one_mul] at h
  change -((m:ℂ)+1)*block m (m+1) w + -((m:ℂ)+1)*w*block (m+1) m w = _ at h
  linear_combination ((m:ℂ)+1)*block_next m m w - h

theorem central_edge (m : ℕ) {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ 1) :
    1 < ((2*((m:ℂ)+1))*block m (m+1) w).re := by
  let a := (2*((m:ℂ)+1))*block m (m+1) w
  have e : a - 1 = ((m:ℂ)+1)*(1-w)*block m m w := center_relation m w
  have hu : w * conj w = 1 := by rw [Complex.mul_conj,normSq_eq_norm_sq,hw]; norm_num
  have hd : (1-w)*(1-conj w) = (normSq (1-w) : ℂ) := by
    rw [← Complex.mul_conj,map_sub,map_one]
  have h : a-1 + conj (a-1) =
      (((m:ℂ)+1)*((normSq (1-w):ℂ)^(m+1)))*area (X^m*(1-X)^m) := by
    rw [e,map_mul,map_mul,map_add,map_natCast,map_one,map_sub,map_one,
      conjugate_block,← hd,pow_succ]
    have h1 := symmetric_difference m hw
    linear_combination ((m:ℂ)+1)*(1-w)*h1 -
      ((m:ℂ)+1)*block m m (conj w)*hu
  rw [Complex.add_conj,sub_re,one_re,← Complex.ofReal_natCast,
    ← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_pow,← Complex.ofReal_mul] at h
  have ht := congrArg Complex.re h
  simp only [Complex.ofReal_one,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at ht
  have hn := normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  change 1 < a.re
  linarith [mul_pos (by positivity :
    0 < ((m:ℝ)+1)*normSq (1-w)^(m+1)) (beta_pos m m)]

#print axioms conjugate_block
#print axioms chord
#print axioms symmetric_difference
#print axioms center_relation
#print axioms central_edge

end DualSmaleMeanValue
