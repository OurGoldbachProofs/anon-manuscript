module

public import GRHDeep.LocalSpectrum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

namespace Local
open Sharp
variable {X x y h : ℝ}

lemma weight_dist (X x y : ℝ) :
    ‖weight X x - weight X y‖ ≤ |Real.log x - Real.log y| / 16 := by
  have hc (a : ℝ) : IntegrableOn (fun u => wave u (Real.log X - Real.log a)) band := by
    apply Continuous.integrableOn_Icc
    unfold wave
    fun_prop
  unfold weight
  rw [← integral_sub (hc x) (hc y)]
  refine (norm_setIntegral_le_of_norm_le_const (C := 2 * (1/8) * |Real.log x - Real.log y|)
    (show volume band < ⊤ from measure_Icc_lt_top) ?_).trans_eq (by rw [mass]; ring)
  intro u hu
  refine (wave_dist _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  have : |u| ≤ 1/8 := abs_le.mpr ⟨by rw [← neg_div]; exact hu.1, hu.2⟩
  gcongr

lemma weight_upper (X x : ℝ) : ‖weight X x‖ ≤ 1/4 :=
  (norm_setIntegral_le_of_norm_le_const (C := 1) (show volume band < ⊤ from measure_Icc_lt_top)
    (fun _ _ => (unit_wave _ _).le)).trans_eq (by rw [mass, one_mul])

lemma weight_lower (hx : X/4 ≤ x) (hu : x ≤ 2*X) (hX : 0 < X) : 1/8 ≤ ‖weight X x‖ := by
  have hx0 : 0 < x := by linarith
  have he : |Real.log x - Real.log X| ≤ 2 := by
    have h₁ := Real.log_le_log hx0 hu
    have h₂ := Real.log_le_log hX (by linarith : X ≤ 4*x)
    rw [Real.log_mul (by norm_num) hX.ne'] at h₁
    rw [show 4*x = 2*(2*x) by ring, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) hx0.ne'] at h₂
    exact abs_le.mpr ⟨by linarith [Real.log_two_lt_d9], by linarith [Real.log_two_lt_d9]⟩
  have h : ‖weight X X‖ = 1/4 := by
    simp [weight, wave, mass]
  linarith only [h, he, norm_sub_norm_le (weight X X) (weight X x),
    norm_sub_rev (weight X X) (weight X x), weight_dist X x X]

lemma factor_lower (hX : 8 ≤ X) (hx : X/4 ≤ x) (hu : x ≤ 2*X) :
    1/400 ≤ ‖factor X x‖ := by
  have hx0 : 0 < x := by linarith
  have h := phase_separation hX (x := x) ⟨by linarith,hu⟩ (by linarith)
  rw [← wave_pow hx0] at h
  have he : 1/48 ≤ ‖1 - wave (-gap X) (Real.log x)‖ := by
    rw [← one_mul ‖_‖, ← unit_wave (gap X) (Real.log x), ← norm_mul, mul_sub, mul_one,
      show wave (gap X) (Real.log x) * wave (-gap X) (Real.log x) = 1 by
        simp [wave, ← Complex.exp_add]]
    rw [unit_wave]
    exact h
  rw [factor, norm_mul]
  exact le_trans (by norm_num : (1:ℝ)/400 ≤ 1/8 * (1/48))
    (mul_le_mul (weight_lower hx hu (by linarith)) he (by norm_num) (norm_nonneg _))

lemma factor_dist (hX : 8 ≤ X) (x y : ℝ) :
    ‖factor X x - factor X y‖ ≤ |Real.log x - Real.log y| := by
  let f (x : ℝ) := 1 - wave (-gap X) (Real.log x)
  have hu : ‖f x‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [unit_wave,norm_one]; norm_num)
  have hd : ‖f x - f y‖ ≤ 2 * (1/4) * |Real.log x - Real.log y| := by
    rw [show f x - f y = wave (-gap X) (Real.log y) - wave (-gap X) (Real.log x) by
      unfold f; ring, norm_sub_rev]
    refine (wave_dist _ _ _).trans ?_
    rw [abs_neg, abs_of_pos (gap_pos hX)]
    have := gap_le hX
    gcongr
  change ‖weight X x * f x - weight X y * f y‖ ≤ _
  rw [show weight X x * f x - weight X y * f y =
    (weight X x - weight X y) * f x + weight X y * (f x - f y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h₁ := mul_le_mul (weight_dist X x y) hu (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (weight_upper X y) hd (norm_nonneg _) (by norm_num)
  linarith only [h₁,h₂,abs_nonneg (Real.log x - Real.log y)]

lemma factor_shift (hX : 8 ≤ X) (hx : X/4 ≤ x) (hh : 0 ≤ h) :
    ‖factor X (x+h) - factor X x‖ ≤ 4*h/X := by
  have hx0 : 0 < x := by linarith
  refine (factor_dist hX _ _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx0 (by linarith))),
    ← Real.log_div (by positivity) hx0.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  have hX0 : 0 < X := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hx hh]

end Local
end
end GRHDeep
