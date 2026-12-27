module

public import FunctionFieldBSDBrauerSiegel.FunctionFieldInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

open Finset

def logSeries (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range n, z^(j+1) / ((j : ℂ) + 1)

theorem radialDerivative (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w => Complex.log (1 - w) + logSeries n w)
      (-(z^n) / (1-z)) z := by
  have hn : z ≠ 1 := by intro e; simp [e] at hz
  have hs : 1 - z ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])
  have hL : HasDerivAt (fun w : ℂ => Complex.log (1-w)) ((1-z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hs).comp z ((hasDerivAt_id' z).const_sub 1)
  have hS : HasDerivAt (logSeries n) (∑ j ∈ range n, z^j) z := by
    apply HasDerivAt.fun_sum
    intro j _
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    convert (hasDerivAt_pow (j+1) z).div_const ((j : ℂ) + 1) using 1
    push_cast
    field_simp
  have e : -(z^n) / (1-z) = (1-z)⁻¹ * (-1) + ∑ j ∈ range n, z^j := by
    rw [geom_sum_eq hn, ← neg_sub z 1]
    have : z - 1 ≠ 0 := sub_ne_zero.mpr hn
    field_simp
    ring
  rw [e]
  exact hL.add hS

theorem radialRemainder (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.log (1-z) + logSeries n z‖ ≤ ‖z‖^(n+1) / (1-‖z‖) := by
  let s := Metric.closedBall (0 : ℂ) ‖z‖
  have small (w : ℂ) (hw : w ∈ s) : ‖w‖ ≤ ‖z‖ := by simpa [s] using hw
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w : ℂ => Complex.log (1-w) + logSeries n w)
    (s := s) (f' := fun w : ℂ => -(w^n) / (1-w)) (C := ‖z‖^n / (1-‖z‖))
    (fun w hw => (radialDerivative n ((small w hw).trans_lt hz)).hasDerivWithinAt)
    (by
      intro w hw
      rw [norm_div, norm_neg, norm_pow]
      have h1 := small w hw
      have h2 : 1-‖z‖ ≤ ‖1-w‖ := by
        simpa using (sub_le_sub_left h1 ‖(1 : ℂ)‖).trans (norm_sub_norm_le 1 w)
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h1 n) (by linarith) h2)
    (convex_closedBall (0 : ℂ) ‖z‖) (x := 0) (y := z)
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [s])
  have e : logSeries n 0 = 0 := by simp [logSeries]
  rw [sub_zero, Complex.log_one, e, zero_add, sub_zero, sub_zero, div_mul_eq_mul_div,
      ← pow_succ] at h
  exact h

theorem radialSeriesReal (z : ℂ) (a : ℝ) (n : ℕ) :
    (logSeries n (a*z)).re =
      ∑ j ∈ range n, (a^(j+1) / ((j : ℝ)+1)) * (z^(j+1)).re := by
  unfold logSeries
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_pow, ← Complex.ofReal_pow,
    show (j : ℂ) + 1 = ↑((j : ℝ)+1) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem radialChord {z : ℂ} (hz : ‖z‖ = 1) (a : ℝ) :
    ‖1 - a*z‖^2 = (1-a)^2 + a * ‖1-z‖^2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq z, hz]
  simp
  ring

theorem radialComparison {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    {a : ℝ} (ha : 0 < a) :
    Real.log ‖1-z‖ ≤ Real.log ‖1-a*z‖ - Real.log a / 2 := by
  have h0 : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have h : a * ‖1-z‖^2 ≤ ‖1-a*z‖^2 := by
    rw [radialChord hz]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_mul ha.ne' (by positivity), Real.log_pow, Real.log_pow] at h'
  push_cast at h'
  linarith

#print axioms radialDerivative
#print axioms radialRemainder
#print axioms radialSeriesReal
#print axioms radialChord
#print axioms radialComparison

end FunctionFieldBSDBrauerSiegel
