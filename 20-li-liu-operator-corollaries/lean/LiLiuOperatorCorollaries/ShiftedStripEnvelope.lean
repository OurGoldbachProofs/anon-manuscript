import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open Real

theorem scale_invariance {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : H) (T : H →L[ℝ] H) {c : ℝ} (hc : 0 < c) :
    ‖c⁻¹ • v‖ ^ 2 * ‖(c^2) • T‖ = ‖v‖ ^ 2 * ‖T‖ := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
    Real.norm_of_nonneg (sq_nonneg _)]
  field_simp

theorem block_exponent {a x y j k : ℝ} (hx : a ≤ x) (hy : a ≤ y)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (L : ℝ) :
    2*a*L-x*j-y*k ≤ -a*(j+k-2*L) := by
  nlinarith [mul_le_mul_of_nonneg_right hx hj, mul_le_mul_of_nonneg_right hy hk]

theorem strip_block {N a x y j k : ℝ} (hn : 0 < N) (ha : a < 1/2)
    (hx : x = a ∨ x = 1/2) (hy : y = a ∨ y = 1/2) (hj : 0 ≤ j) (hk : 0 ≤ k) :
    N ^ (2*a) * exp (-x*j-y*k) ≤ exp (-a*(j+k-2*log N)) := by
  rw [rpow_def_of_pos hn, ← exp_add, exp_le_exp]
  have h := block_exponent (a := a) (x := x) (y := y)
    (by rcases hx with rfl|rfl <;> linarith) (by rcases hy with rfl|rfl <;> linarith) hj hk (log N)
  linarith

def crossover (L S : ℝ) := 2 * log (L^2/S)

def stripEnvelope (L S a d : ℝ) := min (S * exp ((1/2-a)*d)) (L^2 * exp (-a*d))

theorem branch_order {L S : ℝ} (hL : 0 < L) (hS : 0 < S) (a d : ℝ) :
    S * exp ((1/2-a)*d) ≤ L^2 * exp (-a*d) ↔ d ≤ crossover L S := by
  rw [← div_le_iff₀ (exp_pos _), mul_div_assoc, ← exp_sub, mul_comm S,
    ← le_div_iff₀ hS, ← le_log_iff_exp_le (by positivity)]
  unfold crossover
  constructor <;> intro h <;> linarith

theorem branch_crossing {L S : ℝ} (hL : 0 < L) (hS : 0 < S) (a d : ℝ) :
    S * exp ((1/2-a)*d) = L^2 * exp (-a*d) ↔ d = crossover L S := by
  rw [← div_eq_iff (exp_pos _).ne', mul_div_assoc, ← exp_sub, mul_comm S,
    ← eq_div_iff hS.ne', ← exp_log (show 0 < L^2/S by positivity), Real.exp_injective.eq_iff]
  unfold crossover
  constructor <;> intro h <;> linarith

theorem peak_factor {L S : ℝ} (hL : 0 < L) (hS : 0 < S) (e : ℝ) :
    exp (e * crossover L S) = (L^2/S) ^ (2*e) := by
  rw [rpow_def_of_pos (by positivity)]
  unfold crossover
  ring_nf

theorem fixed_strip_peak {L S : ℝ} (hL : 0 < L) (hS : 0 < S) (a : ℝ) :
    stripEnvelope L S a (crossover L S) = S ^ (2*a) * L ^ (2-4*a) := by
  rw [stripEnvelope, min_eq_left ((branch_order hL hS _ _).mpr le_rfl),
    rpow_def_of_pos hS, rpow_def_of_pos hL, ← exp_add, crossover,
    log_div (by positivity) hS.ne', log_pow]
  conv_lhs => lhs; rw [← exp_log hS]
  rw [← exp_add]
  push_cast
  ring_nf

theorem optimized_peak {L S : ℝ} (hL : 1 < L) (hS : 1 ≤ S) :
    exp (1/(4*log L) * crossover L S) ≤ exp 1 := by
  have hl := log_pos hL
  have hs := log_nonneg hS
  rw [exp_le_exp, crossover, log_div (by positivity) (by positivity), log_pow]
  push_cast
  field_simp
  linarith

theorem optimized_strip {L S : ℝ} (hL : 1 ≤ log L) (hS : 1 ≤ S) (hp : 0 < L) :
    S * exp (1/(4*log L) * crossover L S) * (1 + min L (1/(4*log L))⁻¹) ≤
      5 * exp 1 * S * log L := by
  have hl : 1 < L := (log_pos_iff hp.le).mp (by linarith)
  calc
    _ ≤ S * exp 1 * (1 + (1/(4*log L))⁻¹) := by
      gcongr
      · exact exp_le_exp.mp (optimized_peak hl hS)
      · exact min_le_right _ _
    _ ≤ S * exp 1 * (5 * log L) := by
      rw [one_div, inv_inv]
      gcongr
      linarith
    _ = _ := by ring

def optimum (D : ℝ) := (D+4-sqrt (D^2+16))/(4*D)

theorem optimum_range {D : ℝ} (hd : 0 < D) : 0 < optimum D ∧ optimum D < 1/2 := by
  have hs := Real.sq_sqrt (show 0 ≤ D^2+16 by positivity)
  have hp := Real.sqrt_nonneg (D^2+16)
  unfold optimum
  constructor
  · apply div_pos _ (by positivity)
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

theorem optimum_root {D : ℝ} (hd : 0 < D) :
    D - 1 / optimum D + 1 / (1/2-optimum D) = 0 := by
  obtain ⟨h,k⟩ := optimum_range hd
  have hu := sub_pos.mpr k
  apply mul_right_cancel₀ (mul_pos h hu).ne'
  rw [zero_mul, add_mul, sub_mul, one_div (optimum D), inv_mul_cancel_left₀ h.ne',
    mul_comm (optimum D), one_div (1/2-optimum D), inv_mul_cancel_left₀ hu.ne']
  unfold optimum
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ D^2+16 by positivity)]

theorem envelope_log_derivative {S e : ℝ} (D : ℝ) (hS : 0 < S)
    (he : 0 < e) (hk : e < 1/2) :
    HasDerivAt (fun x : ℝ => log (S * exp (D*x) * (1/x + 1/(1/2-x))))
      (D - 1/e + 1/(1/2-e)) e := by
  have h := sub_pos.mpr hk
  have u := hasDerivAt_id' e
  have v := (hasDerivAt_const e (1/2 : ℝ)).sub u
  have w := ((hasDerivAt_const e S).mul ((u.const_mul D).exp)).mul
    ((u.inv he.ne').add (v.inv h.ne'))
  convert w.log (by dsimp; positivity) using 1
  · simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, Pi.sub_apply, one_div]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, Pi.sub_apply]
  rw [eq_div_iff (by positivity)]
  generalize 1 / 2 - e = a at h ⊢
  field_simp
  ring

theorem log_slope_strict (D : ℝ) :
    StrictMonoOn (fun e : ℝ => D - 1/e + 1/(1/2-e)) (Set.Ioo 0 (1/2)) := by
  intro x hx y hy h
  exact add_lt_add (sub_lt_sub_left (one_div_lt_one_div_of_lt hx.1 h) _)
    (one_div_lt_one_div_of_lt (sub_pos.mpr hy.2) (by linarith))

theorem width_criterion {η M δ : ℝ} (hη : 0 < η) (hk : η < 1/2)
    (hm : 0 ≤ M) (hd : 0 ≤ δ) :
    (4*η*(1-η)*M^2 ≤ δ^2 ↔ M ≤ δ/(2*sqrt (η*(1-η)))) ∧
    (4*η*(1-η)*M^2 = δ^2 ↔ M = δ/(2*sqrt (η*(1-η)))) := by
  have hp : 0 < η*(1-η) := mul_pos hη (by linarith)
  have he : 4*η*(1-η)*M^2 = (M*(2*sqrt (η*(1-η))))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
    ring
  rw [he, le_div_iff₀ (by positivity), eq_div_iff (by positivity : 2*sqrt (η*(1-η)) ≠ 0)]
  have h : 0 ≤ M*(2*sqrt (η*(1-η))) := by positivity
  constructor <;> constructor <;> intro e <;> nlinarith

theorem width_gain {δ L S : ℝ} (hd : 0 < δ) (hl : 1 < L) (hs : 0 < S) :
    (δ^2/(4*(S*log L)^2)) / (δ^2/(4*(L^2)^2)) = L^4/(S^2*(log L)^2) := by
  have := log_pos hl
  field_simp

end
