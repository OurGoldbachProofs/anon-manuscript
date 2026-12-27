import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

noncomputable def firstRamp (z : ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1, (1 - (x : ℂ)) * Complex.exp (z * x)

theorem ramp_eval (z : ℂ) (hz : z ≠ 0) :
    firstRamp z = (Complex.exp z - 1 - z) / z ^ 2 := by
  let F := fun t : ℂ => ((1 - t) / z + 1 / z ^ 2) * Complex.exp (z * t)
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => F y)
      ((1 - (x : ℂ)) * Complex.exp (z * x)) x := by
    apply HasDerivAt.comp_ofReal
    have h := hasDerivAt_id' (x : ℂ)
    convert (((h.const_sub 1).div_const z).add_const (1 / z ^ 2)).mul
      (h.const_mul z).cexp using 1
    field_simp
    ring
  unfold firstRamp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F]
  field_simp
  ring

noncomputable def tent (x : ℝ) : ℂ := 1 - (↑|x| : ℂ)

theorem tent_split (z : ℂ) :
    (∫ x : ℝ in (-1 : ℝ)..1, tent x * Complex.exp (z * x)) =
      firstRamp (-z) + firstRamp z := by
  let f := fun x : ℝ => tent x * Complex.exp (z * x)
  have hc : Continuous f := by unfold f tent; fun_prop
  change (∫ x in (-1 : ℝ)..1, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
  have h : (∫ x in (0 : ℝ)..1, f (-x)) = ∫ x in (-1 : ℝ)..0, f x := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a := 0) (b := 1) f)
  rw [← h]
  unfold firstRamp
  apply congrArg₂ (· + ·)
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hx
    have hx0 := hx.1
    simp [f, tent, abs_of_nonneg hx0]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hx
    have hx0 := hx.1
    simp [f, tent, abs_of_nonneg hx0]

noncomputable def tentValue (u : ℝ) : ℝ :=
  if u = 0 then 1 else 2 * (1 - Real.cos u) / u ^ 2

theorem tent_fourier (u : ℝ) :
    (∫ x : ℝ in (-1 : ℝ)..1, tent x * Complex.exp (u * Complex.I * x)) =
      (tentValue u : ℂ) := by
  rw [tent_split]
  by_cases hu : u = 0
  · subst u
    have h : firstRamp 0 = 1 / 2 := by
      have r (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ) - (y : ℂ)^2 / 2)
          ((1 - (x : ℂ)) * Complex.exp (0 * x)) x := by
        apply HasDerivAt.comp_ofReal (e := fun y : ℂ => y - y^2 / 2)
        have hh := hasDerivAt_id' (x : ℂ)
        convert hh.sub ((hh.pow 2).div_const 2) using 1
        norm_num
      unfold firstRamp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => r x)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num
    simp [tentValue, h]
    ring
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have hz := mul_ne_zero hu' Complex.I_ne_zero
  rw [ramp_eval _ (neg_ne_zero.mpr hz), ramp_eval _ hz, neg_sq, mul_pow, Complex.I_sq,
    tentValue, ite_eq_right hu]
  push_cast
  rw [Complex.cos, neg_mul]
  field_simp
  ring

theorem tent_sinc (v : ℝ) :
    tentValue (2 * v) = Real.sinc v ^ 2 := by
  by_cases h : v = 0
  · simp [h, tentValue]
  rw [tentValue, ite_eq_right (mul_ne_zero (by norm_num) h), Real.sinc_of_ne_zero h,
    Real.cos_two_mul]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq v]

end EffectiveZeroSpacingAndShortPrimes
