module
public import DualSmaleMeanValue.DsmHalfCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex Filter Topology
open scoped ComplexConjugate
namespace DualSmaleMeanValue

lemma block_first (k n : ℕ) (w : ℂ) :
    weightedBlock k (n+1) w - 1 = ((n:ℂ)+1)*(1-w)*block k n w := by
  let F := (1-X)^(k+1)*(1-C w*X)^(n+1)
  have e : derivative F =
      C (-((k:ℂ)+1)) * ((1-X)^k*(1-C w*X)^(n+1)) +
      C (-((n:ℂ)+1)*w) * ((1-X)^(k+1)*(1-C w*X)^n) := by
    dsimp only [F]
    rw [derivative_mul,derivative_pow,derivative_pow,map_sub,map_sub,derivative_one,
      derivative_X,derivative_C_mul,derivative_X,mul_one,Nat.add_sub_cancel,Nat.add_sub_cancel,
      Nat.cast_succ,Nat.cast_succ]
    simp only [map_neg,map_add,map_one,map_mul]
    ring
  have h := area_der F
  rw [e,map_add,area_scale,area_scale] at h
  simp only [F,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_C,sub_self,
    zero_pow (Nat.succ_ne_zero _),zero_mul,one_pow,mul_zero,sub_zero,mul_one] at h
  rw [weightedBlock,Nat.cast_succ]
  have bh := block_next k n w
  unfold block at *
  linear_combination ((n:ℂ)+1)*bh - h

lemma unit_shift {w : ℂ} (hw : ‖w‖ = 1) :
    (1-w)^2 = -w * (normSq (1-w):ℂ) ∧ 2*(1-w).re = normSq (1-w) := by
  have h : w * conj w = 1 := by rw [mul_conj,normSq_eq_norm_sq,hw]; norm_num
  constructor
  · rw [← mul_conj,map_sub,map_one]
    linear_combination (w-1)*h
  · have u : normSq w = 1 := by rw [normSq_eq_norm_sq,hw,one_pow]
    simp only [normSq_apply,sub_re,sub_im,one_re,one_im] at u ⊢
    linarith

lemma tangent_identity (k n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    2*((k:ℝ)+n+2)*((weightedBlock k (n+2) w).re-1) =
      ((n:ℝ)+2)*normSq (1-w)*(1-2*((n:ℝ)+1)*(w*block k n w).re) := by
  have a := block_first k (n+1) w
  have b := block_first k n w
  rw [Nat.cast_succ] at a
  rw [weightedBlock,Nat.cast_succ] at b
  have h : ((k:ℂ)+n+2)*(weightedBlock k (n+2) w-1) =
      ((n:ℂ)+2)*((1-w)+((n:ℂ)+1)*(1-w)^2*block k n w) := by
    linear_combination ((k:ℂ)+n+2)*a + ((n:ℂ)+2)*(1-w)*b
  rw [(unit_shift hw).1] at h
  have e := congrArg Complex.re h
  simp only [mul_re,mul_im,sub_re,sub_im,add_re,add_im,ofReal_re,ofReal_im,neg_re,neg_im,
    natCast_re,natCast_im,one_re,one_im,re_ofNat,im_ofNat,zero_add,zero_mul,sub_zero,
    mul_zero,add_zero] at e ⊢
  have t := (unit_shift hw).2
  rw [sub_re,one_re] at t
  linear_combination 2*e + ((n:ℝ)+2)*t

lemma tangent_witness (k n : ℕ) (hn : k < n+1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ≠ 1 ∧ (weightedBlock k (n+2) w).re < 1 := by
  let w : ℝ → ℂ := fun t => ⟨Real.sqrt (1-t^2),t⟩
  have hw : Continuous w := by
    rw [show w = fun t : ℝ => ((Real.sqrt (1-t^2):ℝ):ℂ) + (t:ℂ)*I by
      funext t
      apply Complex.ext <;> simp [w]]
    fun_prop
  have h0 : w 0 = 1 := by apply Complex.ext <;> simp [w]
  have hf : Continuous (block k n) := by
    clear hn
    induction n generalizing k with
    | zero => simp_rw [show block k 0 = fun w => 1/((k:ℂ)+1) from funext (block_zero k)]
              exact continuous_const
    | succ n ih =>
      rw [show block k (n+1) = fun w => (1-w)*block k n w + w*block (k+1) n w from
        funext (block_next k n)]
      exact ((continuous_const.sub continuous_id).mul (ih k)).add (continuous_id.mul (ih _))
  have e : block k n 1 = 1/((k:ℂ)+n+1) := by
    rw [block,map_one,one_mul,← pow_add,← Nat.cast_add]
    exact (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero (k+n))).mpr
      ((mul_comm _ _).trans (area_at_one (k+n)))
  let f : ℝ → ℝ := fun t => 2*((n:ℝ)+1)*(w t*block k n (w t)).re
  have hc : Continuous f := continuous_const.mul
    (Complex.continuous_re.comp (hw.mul (hf.comp hw)))
  have he : 1 < f 0 := by
    dsimp only [f]
    rw [h0,one_mul,e,show 1/((k:ℂ)+n+1) = ((1/((k:ℝ)+n+1):ℝ):ℂ) by push_cast; rfl,
      ofReal_re,mul_one_div,lt_div_iff₀ (by positivity)]
    have ht : (k:ℝ) < n+1 := by exact_mod_cast hn
    linarith
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < f t :=
    ((hc.continuousAt.eventually (lt_mem_nhds he)) : ∀ᶠ t in 𝓝 (0:ℝ), 1 < f t).filter_mono
      nhdsWithin_le_nhds
  have hpos' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hpos,hsmall⟩ := (hp.and (hpos'.and
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num) |>.filter_mono nhdsWithin_le_nhds))).exists
  change 0 < t at hpos
  have hu : ‖w t‖ = 1 := by
    have es : ‖w t‖^2 = 1 := by
      rw [← normSq_eq_norm_sq,normSq_apply]
      change Real.sqrt (1-t^2)*Real.sqrt (1-t^2) + t*t = 1
      rw [Real.mul_self_sqrt (by nlinarith : 0 ≤ 1-t^2)]
      ring
    nlinarith [norm_nonneg (w t)]
  have ne : w t ≠ 1 := fun u => hpos.ne' (congrArg Complex.im u)
  refine ⟨w t,hu,ne,?_⟩
  have hs : 0 < normSq (1-w t) := normSq_pos.mpr (sub_ne_zero.mpr ne.symm)
  have ht' := tangent_identity k n hu
  apply sub_neg.mp
  apply neg_of_mul_neg_right _ (by positivity : (0:ℝ) ≤ 2*((k:ℝ)+n+2))
  rw [ht']
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ht)

theorem block_real_threshold (k n : ℕ) :
    (∀ w : ℂ, ‖w‖ ≤ 1 → 1 ≤ (weightedBlock k n w).re) ↔ n ≤ k+1 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    obtain ⟨w,hw,_,hl⟩ := tangent_witness k m (by omega)
    exact hl.not_ge (h w hw.le)
  · intro h w hw
    by_cases hn : n = 0
    · subst n
      rw [weightedBlock,block_zero,Nat.cast_zero,add_zero,
        mul_one_div,div_self (by exact_mod_cast Nat.succ_ne_zero k),one_re]
    by_cases he : w = 1
    · subst w
      have e := area_at_one (k+n)
      rw [Nat.cast_add,pow_add] at e
      rw [weightedBlock,block,map_one,one_mul,e,one_re]
    exact (half_disk k n (Nat.pos_of_ne_zero hn) h w hw he).le

#print axioms block_first
#print axioms unit_shift
#print axioms tangent_identity
#print axioms tangent_witness
#print axioms block_real_threshold

end DualSmaleMeanValue
