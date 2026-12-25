module

public import GRHPillars.LogAnnulus

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.AtOne
noncomputable section

open Complex DirichletCharacter Contour
open scoped ComplexOrder

/-- Positive coefficients at a real argument majorize all twists to its right. -/
theorem comparison {a b : ℕ → ℂ} {s : ℂ} {x : ℝ} (hs : x ≤ s.re)
    (ha : LSeriesSummable a s) (hb : LSeriesSummable b x)
    (hp : ∀ n, 0 ≤ b n) (hc : ∀ n, ‖a n‖ ≤ ‖b n‖) :
    ‖LSeries a s‖ ≤ ‖LSeries b x‖ := by
  have he (n : ℕ) : ‖LSeries.term b x n‖ = (LSeries.term b x n).re := by
    have h := Complex.nonneg_iff.mp (LSeries.term_nonneg (hp n) x)
    have H : LSeries.term b x n = ((LSeries.term b x n).re : ℂ) := by
      apply Complex.ext
      · rfl
      · exact h.2.symm
    exact (congrArg norm H).trans (Complex.norm_of_nonneg h.1)
  refine (norm_tsum_le_tsum_norm ha.norm).trans ((ha.norm.tsum_le_tsum ?_ hb.norm).trans ?_)
  · intro n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ofReal_re]
    split
    · exact le_rfl
    · rename_i hn
      have h : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact div_le_div₀ (norm_nonneg _) (hc n) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le h hs)
  · simp_rw [he]
    rw [← Complex.re_tsum hb]
    exact re_le_norm _

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

theorem values_le_zeta {x : ℝ} (hx : 1 < x) :
    ‖χ.LFunction x‖ ≤ ‖riemannZeta x‖ ∧ ‖(χ.LFunction x)⁻¹‖ ≤ ‖riemannZeta x‖ := by
  have h : 1 < (x : ℂ).re := hx
  rw [χ.LFunction_eq_LSeries h, ← LSeries_one_eq_riemannZeta h,
    inv_eq_of_mul_eq_one_right (LSeries.mul_mu_eq_one χ h)]
  have hb := LSeriesSummable_one_iff.mpr h
  constructor
  · exact comparison le_rfl (χ.LSeriesSummable_of_one_lt_re h) hb (fun _ => zero_le_one)
      fun n => by simpa using χ.norm_le_one n
  · refine comparison le_rfl (χ.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h)) hb (fun _ => zero_le_one) ?_
    intro n
    rw [Pi.mul_apply, Pi.one_apply, norm_mul, norm_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (by
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one)

theorem derivative_le_zeta {s : ℂ} {x : ℝ} (hx : 1 < x) (hs : x ≤ s.re) :
    ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv riemannZeta x‖ := by
  have h : 1 < (x : ℂ).re := hx
  have h' := hx.trans_le hs
  have hZ : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) x =
      -logDeriv riemannZeta x := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h, neg_div]
    rfl
  rw [← norm_neg, ← Perron.LSeries_twistedCoefficient_eq χ h', ← norm_neg (logDeriv _ _),
    ← hZ]
  refine comparison hs (χ.LSeriesSummable_twist_vonMangoldt h')
    (ArithmeticFunction.LSeriesSummable_vonMangoldt h) ?_ ?_
  · exact fun n => Complex.nonneg_iff.mpr ⟨ArithmeticFunction.vonMangoldt_nonneg, rfl⟩
  · intro n
    rw [Perron.twistedCoefficient, Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem zeta_pole_bound {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    ‖riemannZeta ((1+d : ℝ) : ℂ)‖ ≤ 225 * d⁻¹ := by
  let x : ℂ := ((1+d : ℝ) : ℂ)
  have hx : 1 < x.re := by simp [x, hd]
  have hx1 : x ≠ 1 := by rintro h; simp [h] at hx
  have hx2 : ‖x‖ ≤ 2 := by rw [Complex.norm_of_nonneg (by positivity : 0 ≤ 1+d)]; linarith
  have h := DirichletGrowth.norm_regularizedLFunction_le (1 : DirichletCharacter ℂ 1)
    (show 1/8 ≤ x.re by linarith)
  rw [ite_eq_left rfl, LFunctionTrivChar₁, Function.update_of_ne hx1, LFunctionTrivChar,
    LFunction_modOne_eq, norm_mul, Nat.cast_one, mul_one] at h
  have he : ‖x-1‖ = d := by simp [x, hd.le]
  rw [he] at h
  rw [← div_eq_mul_inv, le_div_iff₀ hd, mul_comm]
  exact h.trans (by nlinarith only [hx2, norm_nonneg x])

/-- The constant here is independent of the character and its modulus. -/
def rate : ℝ := 20 * logControlConstant + 1

theorem rate_pos : 0 < rate := by
  have := explicit_log_control.1
  unfold rate
  positivity

theorem right_derivative (hg : PrimitiveGRH) {s : ℂ} {d : ℝ} (hd : 0 < d)
    (hu : d ≤ 1) (hs : 1+d ≤ s.re) :
    ‖logDeriv χ.LFunction s‖ ≤ rate * d⁻¹ := by
  let x : ℂ := ((1+d : ℝ) : ℂ)
  let ψ : DirichletCharacter ℂ 1 := 1
  have hx : 1 < x.re := by simp [x, hd]
  have hx1 : x ≠ 1 := by rintro h; simp [h] at hx
  have hsep (ρ : ℂ) (hρ : 0 < ρ.re) (hz : regularizedL ψ ρ = 0) :
      1/2 ≤ ‖((1+d : ℝ) : ℂ) + (0 : ℝ) * I - ρ‖ := by
    apply le_trans _ (re_le_norm _)
    rw [sub_re, regularizedL_zero_line ψ (all_of_primitive hg) hρ hz]
    simp
    linarith
  have h := explicit_log_control.2 1 ψ (1+d) 0 (1/2) ⟨by linarith, by linarith⟩
    (by norm_num) hsep
  simp only [ofReal_zero, zero_mul, add_zero] at h
  have hH : logHeight 1 0 ≤ 3 := by
    norm_num [logHeight]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hL := LFunction_ne_zero_of_one_le_re ψ (Or.inr hx1) hx.le
  have hl := logDeriv_regularizedL_eq ψ hx1 hL
  rw [LFunction_modOne_eq, show principalFlag ψ = 1 by simp [principalFlag, ψ]] at hl
  have he : ‖(1 : ℂ) / (x-1)‖ = d⁻¹ := by
    rw [norm_div, norm_one, one_div, show ‖x-1‖ = d by simp [x, hd.le]]
  have ht : ‖logDeriv (regularizedL ψ) x‖ ≤ 9 * logControlConstant := by
    refine h.trans ?_
    have := explicit_log_control.1
    linarith [mul_le_mul_of_nonneg_left hH this.le]
  have hD := one_le_inv₀ hd |>.mpr hu
  refine (derivative_le_zeta χ (by linarith : 1 < 1+d) hs).trans ?_
  change ‖logDeriv riemannZeta x‖ ≤ _
  rw [eq_sub_of_add_eq hl.symm]
  refine (norm_sub_le _ _).trans ?_
  rw [he, rate]
  have := explicit_log_control.1
  linarith [mul_le_mul_of_nonneg_left hD this.le]

theorem log_lower {q : ℕ} (hq : 2 ≤ q) : 1 < Real.log (3 * (q : ℝ)) := by
  have h : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₄ : 1 < Real.log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  exact h₄.trans_le (Real.log_le_log (by norm_num) (by linarith))

theorem outer_derivative (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ ≠ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 5/4) :
    ‖logDeriv χ.LFunction (2+z)‖ ≤ rate * Real.log (3 * (q : ℝ)) := by
  have hl := log_lower hq
  by_cases hσ : (2+z).re ≤ 2
  · have hσ' : 3/4 ≤ (2+z).re := by
      norm_num
      linarith [neg_le_abs z.re, abs_re_le_norm z]
    have hsep (ρ : ℂ) (hρ : 0 < ρ.re) (hz : regularizedL χ ρ = 0) :
        1/4 ≤ ‖((2+z).re : ℂ) + (↑(2+z).im : ℂ) * I - ρ‖ := by
      apply le_trans _ (re_le_norm _)
      rw [sub_re, regularizedL_zero_line χ (all_of_primitive hg) hρ hz]
      rw [Complex.re_add_im]
      linarith
    have h := explicit_log_control.2 q χ (2+z).re (2+z).im (1/4)
      ⟨by linarith, hσ⟩ (by norm_num) hsep
    rw [Complex.re_add_im, regularizedL, ite_eq_right hχ] at h
    have hH : logHeight q (2+z).im ≤ 2 * Real.log (3 * (q : ℝ)) := by
      rw [logHeight, show (2:ℝ) * Real.log (3*(q:ℝ)) = Real.log ((3*(q:ℝ))^2) by
        rw [Real.log_pow]; norm_num]
      apply Real.log_le_log (by positivity)
      have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
      have h₁ : |(2+z).im| ≤ 5/4 := by simpa using (abs_im_le_norm z).trans hz
      nlinarith only [hq', mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) q)]
    refine h.trans ?_
    unfold rate
    have := explicit_log_control.1
    linarith [mul_le_mul_of_nonneg_left hH this.le,
      mul_pos this (zero_lt_one.trans hl)]
  · refine (right_derivative χ hg (by norm_num : (0:ℝ) < 1) le_rfl (by linarith)).trans ?_
    rw [inv_one, mul_one]
    exact le_mul_of_one_le_right rate_pos.le hl.le

end
end GRHPillars.AtOne
