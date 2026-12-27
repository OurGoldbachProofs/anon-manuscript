import EffectiveZeroSpacingAndShortPrimes.TriangleTransform
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

noncomputable def deduction (k : ℤ) : ℝ := tentValue (k * Real.pi) / 2

noncomputable def combMass (k : ℤ) : ℝ := 1 / 2 - deduction k

theorem comb_origin : combMass 0 = 0 := by
  simp [combMass, deduction, tentValue]

theorem comb_even (k : ℤ) (hk : k ≠ 0) (he : Even k) : combMass k = 1 / 2 := by
  have h : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Real.pi_ne_zero
  simp [combMass, deduction, tentValue, h, Real.cos_int_mul_pi, he.neg_one_zpow]

theorem comb_odd (k : ℤ) (ho : Odd k) :
    combMass k = 1 / 2 - 2 / (Real.pi ^ 2 * (k : ℝ)^2) := by
  have hk : k ≠ 0 := by obtain ⟨j,hj⟩ := ho; omega
  have h : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Real.pi_ne_zero
  rw [combMass, deduction, tentValue, ite_eq_right h, Real.cos_int_mul_pi, ho.neg_one_zpow]
  ring

theorem comb_positive (k : ℤ) (hk : k ≠ 0) : 0 < combMass k := by
  rcases Int.even_or_odd k with he | ho
  · rw [comb_even k hk he]; norm_num
  rw [comb_odd k ho, sub_pos, div_lt_iff₀ (by positivity : 0 < Real.pi ^ 2 * (k : ℝ)^2)]
  have he : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hs : 1 ≤ (k : ℝ)^2 := by nlinarith [sq_abs (k : ℝ)]
  nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hs (sq_nonneg Real.pi)]

theorem no_short_atom (k : ℤ) (h : |(k : ℝ) / 2| < 1 / 2) : combMass k = 0 := by
  by_cases hk : k = 0
  · exact hk ▸ comb_origin
  have he : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

theorem period_pos : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

attribute [local instance] period_pos

theorem tent_character (n : ℤ) :
    (∫ x in (-1 : ℝ)..1, tent x * fourier n (x : AddCircle (2 : ℝ))) = 2 * (deduction n : ℂ) := by
  have h := tent_fourier (n * Real.pi)
  convert h using 1
  · apply intervalIntegral.integral_congr
    intro x _
    simp only [fourier_coe_apply]
    push_cast
    ring_nf
  · unfold deduction
    push_cast
    ring

noncomputable def tentMean : C(AddCircle (2 : ℝ), ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in (-1 : ℝ)..1, tent x * f (x : AddCircle (2 : ℝ))
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, mul_add]
        apply intervalIntegral.integral_add
        all_goals unfold tent; exact Continuous.intervalIntegrable (by fun_prop) _ _
      map_smul' := by
        intro c f
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        ring } 2 (by
      intro f
      change ‖∫ x in (-1 : ℝ)..1, tent x * f (x : AddCircle (2 : ℝ))‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖) ?_).trans (by norm_num; linarith)
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have h : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
      rw [norm_mul, tent, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (abs_nonneg _))
        |>.trans (f.norm_coe_le_norm _))

noncomputable def halfSample (f : C(AddCircle (2 : ℝ), ℂ)) (n : ℤ) : ℂ := 2 * fourierCoeff f n

theorem sample_integral (f : C(AddCircle (2 : ℝ), ℂ)) (n : ℤ) :
    halfSample f n = ∫ x in (-1 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (n / 2 : ℂ) * x) * f (x : AddCircle (2 : ℝ)) := by
  rw [halfSample, fourierCoeff_eq_intervalIntegral _ _ (-1), Complex.real_smul]
  rw [show (-1+2 : ℝ) = 1 by norm_num, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← mul_assoc, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [fourier_coe_apply, smul_eq_mul]
  push_cast
  ring_nf

theorem comb_pairing (f : C(AddCircle (2 : ℝ), ℂ)) (hf : Summable (fourierCoeff f)) :
    HasSum (fun n : ℤ => (combMass n : ℂ) * halfSample f n) (f 0 - tentMean f) := by
  have h := (has_pointwise_sum_fourier_series_of_summable hf 0).sub
    (tentMean.hasSum (hasSum_fourier_series_of_summable hf))
  apply h.congr_fun
  intro n
  rw [fourier_eval_zero, map_smul, smul_eq_mul, smul_eq_mul]
  have he : tentMean (fourier n) = 2 * (deduction n : ℂ) := tent_character n
  rw [he, combMass, halfSample]
  push_cast
  ring

theorem tent_coefficient (n : ℤ) (f : C(AddCircle (2 : ℝ), ℂ))
    (ht : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f (x : AddCircle (2 : ℝ)) = tent x) :
    fourierCoeff f n = (deduction n : ℂ) := by
  have h : deduction (-n) = deduction n := by
    simp [deduction, tentValue]
  have e := tent_character (-n)
  rw [h] at e
  rw [fourierCoeff_eq_intervalIntegral _ _ (-1), Complex.real_smul]
  rw [show (-1+2 : ℝ) = 1 by norm_num, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← show (1 / 2 : ℂ) * (2 * (deduction n : ℂ)) = (deduction n : ℂ) by ring, ← e]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  simp only [ht x hx, smul_eq_mul, mul_comm]

noncomputable def circleTent : C(AddCircle (2 : ℝ), ℂ) :=
  ⟨AddCircle.liftIco 2 (-1) tent,
    AddCircle.liftIco_continuous (by norm_num [tent])
      (Continuous.continuousOn (by unfold tent; fun_prop))⟩

theorem circleTent_value (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    circleTent (x : AddCircle (2 : ℝ)) = tent x := by
  rcases lt_or_eq_of_le hx.2 with h | h
  · exact AddCircle.liftIco_coe_apply (f := tent) (p := (2 : ℝ)) ⟨hx.1, by linarith⟩
  · have e : (x : AddCircle (2 : ℝ)) = ((-1 : ℝ) : AddCircle (2 : ℝ)) := by
      rw [show x = -1 + 2 by linarith, AddCircle.coe_add_period]
    rw [e]
    change AddCircle.liftIco (2 : ℝ) (-1) tent ↑(-1 : ℝ) = _
    rw [AddCircle.liftIco_coe_apply (by constructor <;> norm_num : (-1 : ℝ) ∈ Set.Ico (-1) (-1 + 2))]
    norm_num [tent, h]

theorem deduction_sum : Summable (fourierCoeff circleTent) := by
  have hb := (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left
    (2 / Real.pi ^ 2)
  refine Summable.of_norm_bounded ((hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable.add hb) ?_
  intro n
  rw [tent_coefficient n circleTent circleTent_value, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : n = 0
  · norm_num [h, deduction, tentValue]
  rw [ite_eq_right h, zero_add]
  rcases Int.even_or_odd n with he | ho
  · have u := comb_even n h he
    unfold combMass at u
    rw [show deduction n = 0 by linarith, abs_zero]
    positivity
  · have u := comb_odd n ho
    unfold combMass at u
    rw [show deduction n = 2 / (Real.pi ^ 2 * (n : ℝ)^2) by linarith, abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)

theorem periodic_series (x : ℝ) (hx : |x| ≤ 1) :
    HasSum (fun k : ℤ => (deduction k : ℂ) * fourier k (x : AddCircle (2 : ℝ)))
      (1 - (↑|x| : ℂ)) := by
  have h := has_pointwise_sum_fourier_series_of_summable deduction_sum
    (x : AddCircle (2 : ℝ))
  rw [circleTent_value x (abs_le.mp hx)] at h
  exact h.congr_fun fun k => by rw [tent_coefficient k circleTent circleTent_value, smul_eq_mul]

theorem folded_value :
    1 - circleTent (((3 / 2 : ℝ)) : AddCircle (2 : ℝ)) = (1 / 2 : ℂ) := by
  rw [show (3 / 2 : ℝ) = -1 / 2 + 2 by norm_num, AddCircle.coe_add_period,
    circleTent_value _ (by constructor <;> norm_num)]
  norm_num [tent, abs_of_nonpos]

end EffectiveZeroSpacingAndShortPrimes
