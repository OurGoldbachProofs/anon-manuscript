module

/- Adapted from GRHPillars.OscTranslate, SharpSum and GRHApex.Ankeny
   (Apache-2.0). Evaluate at the scale itself and keep the Mellin factor. -/
public import GRHSynthesisV2.RootSpectrum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.RootSieve
noncomputable section
open GRHPillars GRHPillars.Sharp GRHApplications.Smooth MeasureTheory Set Complex
open scoped Classical
variable {X Y : ℝ} {q : ℕ} [NeZero q]

theorem separation (hX : 8 ≤ X) (hL : 12 ≤ L X) :
    1/8 ≤ ‖(X:ℂ)^((gap X:ℂ)*I) - 1‖ := by
  have hx0 : 0 < X := by linarith
  have hL₀ : 0 < L X := by linarith
  have ha : 5 * L X ≤ 6 * Real.log X := by
    have h3 : Real.log 3 ≤ 2 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)).trans (by norm_num)
    rw [L, Real.log_mul (by norm_num) hx0.ne'] at hL ⊢
    linarith
  have hb : Real.log X ≤ L X := Real.log_le_log hx0 (by linarith : X ≤ 3*X)
  let y := Real.log X * gap X
  have hy : 5/24 ≤ y := by
    rw [show y = Real.log X / (4 * L X) from (div_eq_mul_inv _ _).symm,
      le_div_iff₀ (by positivity)]
    linarith
  have hy' : y ≤ 1/4 := by
    rw [show y = Real.log X / (4 * L X) from (div_eq_mul_inv _ _).symm,
      div_le_iff₀ (by positivity)]
    linarith
  have he : (X:ℂ)^((gap X:ℂ)*I) = Complex.exp ((y:ℂ)*I) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx0.ne'), ← ofReal_log hx0.le,
      ← mul_assoc, ← ofReal_mul]
  rw [he]
  refine le_trans ?_ (le_trans (le_abs_self _) (abs_im_le_norm _))
  rw [sub_im,one_im,sub_zero,exp_ofReal_mul_I_im]
  have hsin := Real.mul_le_sin (by linarith : 0 ≤ y) (by linarith [Real.pi_gt_three])
  exact le_trans (by rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
                     linarith [Real.pi_lt_d2]) hsin

lemma synth_bound {A : ℝ → ℂ} (hX : 8 ≤ X) :
    ‖synth (line X) A X‖ ≤ 1/6 * ((∫ t, ‖A t‖) * X^(line X)) := by
  have hx0 : 0 < X := by linarith
  have hπ : ‖(1/(2 * Real.pi) : ℝ)‖ ≤ 1/6 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  rw [synth, norm_smul]
  refine mul_le_mul hπ ((norm_integral_le_integral_norm _).trans_eq ?_)
    (norm_nonneg _) (by norm_num)
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  simp [norm_cpow_eq_rpow_re_of_pos hx0]

theorem translated {A : ℝ → ℂ} (hX : 8 ≤ X) (hL : 12 ≤ L X) (hi : Integrable A) :
    ‖synth (line X) A X‖ ≤
      4/3 * (∫ t : ℝ, ‖A t - A (t + gap X)‖) * X^(line X) := by
  let B := A - fun t => A (t+gap X)
  have hx0 : 0 < X := by linarith
  have hh : ‖(X:ℂ)^((gap X:ℂ)*I)‖ = 1 := by
    simp [norm_cpow_eq_rpow_re_of_pos hx0]
  have he := congrArg norm (synth_translate (gap X) (line X) hi hx0)
  rw [norm_mul,norm_mul,hh,one_mul] at he
  have h := (mul_le_mul_of_nonneg_right (separation hX hL)
    (norm_nonneg (synth (line X) A X))).trans (he.le.trans (synth_bound (A := B) hX))
  change 1/8 * _ ≤ 1/6 * ((∫ t : ℝ, ‖A t - A (t + gap X)‖) * X^(line X)) at h
  linarith only [h]

theorem smoothed (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hL : 12 ≤ L X) (hY : X ≤ Y) (hq : (q:ℝ) ≤ Y) :
    ‖(∑' n, twist χ n * ramp X X n) -
      (if χ = 1 then (1:ℂ) else 0) * ((X + X/2 : ℝ) : ℂ)‖ ≤
      1500000 * Real.sqrt X * L Y := by
  have hx : 0 < X := by linarith
  rw [ramp_formula hg χ hX (by linarith), add_sub_cancel_left]
  refine (translated hX hL (integrable_wide hg χ hX)).trans ?_
  have hpow : X^(line X) ≤ 7/4 * Real.sqrt X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hx.le,← Real.rpow_mul_natCast hx.le,Nat.cast_ofNat,
      show line X*2 = 2*gap X + 1 by unfold line; ring,Real.rpow_add_one hx.ne']
    exact mul_le_mul_of_nonneg_right ((shift_cost' hX).trans (by norm_num)) hx.le
  have hv := variation hg χ hX hL hY hq
  have hl : 0 < L Y := zero_lt_one.trans_le (one_L (hX.trans hY))
  calc
    _ ≤ 4/3 * (609600 * L Y) * (7/4 * Real.sqrt X) := by gcongr
    _ ≤ _ := by linarith only [mul_nonneg (Real.sqrt_nonneg X) hl.le]

end
end GRHSynthesisV2.RootSieve
