import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import KneserPoulsenHigherLiftSystems.KphPower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Transforms

theorem beta_scaling {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) {a : ℝ} (ha : 0 < a) :
    Complex.Gamma (s+t) *
      (∫ x : ℝ in (0:ℝ)..a, (x:ℂ)^(s-1) * ((a:ℂ)-x)^(t-1)) =
      (a:ℂ)^(s+t-1) * Complex.Gamma s * Complex.Gamma t := by
  rw [Complex.betaIntegral_scaled s t ha,mul_left_comm,← Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht,
    mul_assoc]

theorem gamma_weight {r a c : ℝ} (ha : -1 < a) (hr : 0 < r) :
    (∫ t : ℝ in Set.Ioi 0, t^a * Real.exp (-r*(c+t))) =
      Real.exp (-r*c) * (1/r)^(a+1) * Real.Gamma (a+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := a+1) (by linarith) hr
  rw [mul_assoc,← h,← MeasureTheory.integral_const_mul]
  congr 1
  funext t
  rw [add_sub_cancel_right,mul_add,Real.exp_add,neg_mul r t,mul_left_comm]

/-- An odd lift with two free coordinates acquires a third after Abel integration. -/
theorem abel {v : ℝ} (hv : 0 < v) :
    (∫ y : ℝ in -Real.sqrt v..Real.sqrt v, Real.pi * (v-y^2)) =
      (4 * Real.pi / 3) * v^(3/2:ℝ) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    intervalIntegrable_const ((show Continuous (fun y : ℝ => y^2) by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const,integral_pow]
  rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add_one hv.ne',← Real.sqrt_eq_rpow]
  simp only [smul_eq_mul,Nat.cast_ofNat]
  linear_combination -2 * Real.pi * Real.sqrt v / 3 * Real.sq_sqrt hv.le

def pressure (U : ℝ → ℝ) (x : ℝ) := x * deriv U x - U x

theorem pressure_power {x : ℝ} (hx : 0 < x) (a : ℝ) :
    pressure (fun y => y^a) x = (a-1)*x^a := by
  unfold pressure
  rw [(Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).deriv,
    Real.rpow_sub_one hx.ne']
  field_simp

/-- Radial Gaussian marginal of a power density in two extra coordinates. -/
theorem two_gaussian {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) (σ : ℝ) :
    2*Real.pi*σ * (∫ t : ℝ in Set.Ioi 0, (ρ * Real.exp (-t))^a) =
      2*Real.pi*σ * ρ^a / a := by
  have k (t : ℝ) : (ρ * Real.exp (-t))^a = ρ^a * Real.exp (-a*t) := by
    rw [Real.mul_rpow hρ (Real.exp_pos _).le,← Real.exp_mul]
    congr 2
    ring
  simp_rw [k]
  rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  simp only [mul_zero,Real.exp_zero]
  ring

def score {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (p : E) (w : ℝ) (x : E) :=
  Real.exp (w / τ) * Real.exp (-‖x-p‖^2 / τ)

variable {E : Type*} [NormedAddCommGroup E]

theorem score_eq (τ : ℝ) (p x : E) (w : ℝ) :
    score τ p w x = Real.exp (-power p w x / τ) := by
  unfold score power
  rw [← Real.exp_add]
  congr 1
  ring

theorem laguerre_score {τ : ℝ} (hτ : 0 < τ) (p q x : E) (w v : ℝ) :
    score τ p w x ≤ score τ q v x ↔ power q v x ≤ power p w x := by
  rw [score_eq,score_eq,Real.exp_le_exp,div_le_div_iff_of_pos_right hτ,neg_le_neg_iff]

theorem laplace_square (r : ℝ) :
    0 ≤ 1-4*Real.exp (-r) + 4*Real.exp (-2*r) := by
  rw [show -2*r = -r + -r by ring, Real.exp_add]
  nlinarith only [sq_nonneg (1-2*Real.exp (-r))]

theorem gaussian_negative :
    Real.exp (-1) - 4*Real.exp 0 + 4*Real.exp (-1) ≤ -3/2 := by
  rw [Real.exp_zero, Real.exp_neg,← one_div]
  have h : 1 / Real.exp 1 ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  linarith

end Transforms

end KneserPoulsenHigherLiftSystems
