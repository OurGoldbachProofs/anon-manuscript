module
public import DualSmaleMeanValue.DsmDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

open Metric

lemma interior_zero {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ w : ℂ, ‖w-c‖ = r → ‖F c‖ < ‖F w‖) :
    ∃ w : ℂ, ‖w-c‖ < r ∧ F w = 0 := by
  by_contra! hn
  have nz (x : ℂ) (hx : x ∈ closedBall c r) : F x ≠ 0 := by
    rw [mem_closedBall,dist_eq_norm] at hx
    rcases hx.eq_or_lt with he | he
    · exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (h _ he))
    · exact hn x he
  have dc : DiffContOnCl ℂ F⁻¹ (closedBall c r) :=
    DifferentiableOn.diffContOnCl (by
      rw [isClosed_closedBall.closure_eq]; exact hf.differentiableOn.inv nz)
  have cm := mem_closedBall_self (x:=c) hr.le
  obtain ⟨x,hx,he⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_closedBall
    ⟨c,cm⟩ dc
  have b := frontier_closedBall_subset_sphere hx
  rw [mem_sphere, dist_eq_norm] at b
  have eq : ‖(F c)⁻¹‖ ≤ ‖(F x)⁻¹‖ := he (subset_closure cm)
  rw [norm_inv,norm_inv] at eq
  exact (one_div_lt_one_div_of_lt (norm_pos_iff.mpr (nz c cm)) (h x b)).not_ge
    (by simpa using eq)

lemma power_error (a t : ℂ) (ha : ‖a‖ ≤ 2) (hat : ‖a+t‖ ≤ 2) (n : ℕ) :
    ‖(a+t)^n - a^n - (n:ℂ)*a^(n-1)*t‖ ≤ (n:ℝ)^2*2^n*‖t‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (a+t)^(n+1) - a^(n+1) - ((n+1:ℕ):ℂ)*a^(n+1-1)*t =
        (a+t)*((a+t)^n - a^n - (n:ℂ)*a^(n-1)*t) + (n:ℂ)*a^(n-1)*t^2 := by
      cases n <;> push_cast <;> ring
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul _ (t^2), norm_mul (n:ℂ), norm_pow, norm_pow,
      Complex.norm_natCast]
    have hap : ‖a‖^(n-1) ≤ 2^n := (pow_le_pow_left₀ (norm_nonneg _) ha _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
    apply (add_le_add (mul_le_mul hat ih (norm_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hap
        (Nat.cast_nonneg (α:=ℝ) n)) (sq_nonneg ‖t‖))).trans
    rw [Nat.cast_succ,pow_succ (2:ℝ)]
    have h : 0 ≤ (3*(n:ℝ)+2)*2^n*‖t‖^2 := by positivity
    linarith

def numerator (d : ℕ) (w : ℂ) := (d:ℂ)*w-1+(1-w)^d

lemma localize {d : ℕ} (hd : 10 ≤ d) (hu : d ≤ 12) (c : ℂ)
    (hc : ‖c‖ ≤ 9/10) (ha : 11/10 ≤ ‖1-c‖)
    (he : ‖numerator d c‖ < 1/1000000) :
    ∃ w : ℂ, ‖w-c‖ < 1/100000 ∧ ‖w‖ < 1 ∧ w ≠ 0 ∧ diag (d-2) w = 0 := by
  have hd' : (10:ℝ) ≤ d := by exact_mod_cast hd
  have hu' : (d:ℝ) ≤ 12 := by exact_mod_cast hu
  have hf : Differentiable ℂ (numerator d) := by unfold numerator; fun_prop
  have h (w : ℂ) (hw : ‖w-c‖ = 1/100000) : ‖numerator d c‖ < ‖numerator d w‖ := by
    have h1 : ‖1-c‖ ≤ 19/10 := by linarith [norm_sub_le (1:ℂ) c,norm_one (α:=ℂ)]
    have t := power_error (1-c) (-(w-c)) (by linarith)
      (by linarith [norm_add_le (1-c) (-(w-c)),norm_neg (w-c)]) d
    rw [norm_neg,hw] at t
    have b : (d:ℝ)^2 * 2^d * (1/100000)^2 ≤
        (12:ℝ)^2 * 2^12 * (1/100000)^2 := by gcongr; norm_num
    have v : (11/10:ℝ)^9 ≤ ‖1-c‖^(d-1) := by
      exact (pow_le_pow_left₀ (by norm_num) ha _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have u := norm_sub_norm_le ((1-c)^(d-1)) 1
    rw [norm_pow,norm_one,norm_sub_rev ((1-c)^(d-1))] at u
    have lo : 10*(1/100000) ≤ ‖(d:ℂ)*(1-(1-c)^(d-1))*(w-c)‖ := by
      rw [norm_mul,norm_mul,Complex.norm_natCast,hw]
      have y : 1 ≤ ‖1-(1-c)^(d-1)‖ := by linarith
      nlinarith
    have eq : (d:ℂ)*(1-(1-c)^(d-1))*(w-c) = numerator d w - numerator d c -
        ((1-c + -(w-c))^d - (1-c)^d - (d:ℂ)*(1-c)^(d-1)* (-(w-c))) := by
      rw [show 1-c + -(w-c) = 1-w by ring]
      unfold numerator
      ring
    rw [eq] at lo
    have tt := lo.trans (norm_sub_le _ _)
    linarith [norm_sub_le (numerator d w) (numerator d c)]
  obtain ⟨w,hw,ew⟩ := interior_zero hf (by norm_num : (0:ℝ) < 1/100000) h
  have hn : w ≠ 0 := by
    intro e
    rw [e,zero_sub,norm_neg] at hw
    linarith [norm_sub_le (1:ℂ) c,norm_one (α:=ℂ)]
  refine ⟨w,hw,by linarith [norm_sub_norm_le w c],hn,?_⟩
  have f := diag_identity (d-2) w
  rw [show d-2+2 = d by omega] at f
  unfold numerator at ew
  have e : ((d-2:ℕ):ℂ)+2 = (d:ℂ) := by exact_mod_cast (show d-2+2 = d by omega)
  rw [e, ew] at f
  exact (mul_eq_zero.mp f).resolve_left (mul_ne_zero
    (mul_ne_zero (by exact_mod_cast (show (d-2:ℕ)+1 ≠ 0 by omega))
      (by exact_mod_cast (show d ≠ 0 by omega))) (pow_ne_zero _ hn))

#print axioms interior_zero
#print axioms power_error
#print axioms localize

end DualSmaleMeanValue
