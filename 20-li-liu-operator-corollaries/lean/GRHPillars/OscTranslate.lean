module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.SharpSum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Sharp
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology Classical

variable {X x : ℝ}

/-- On this scale the Perron phase changes by a fixed amount under translation by the gap. -/
theorem phase_separation (hX : 8 ≤ X) (hx : x ∈ Icc (X/8) (2*X)) (hx' : 2 ≤ x) :
    1/48 ≤ ‖(x:ℂ)^((gap X:ℂ)*I) - 1‖ := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < L X := by linarith [one_L hX]
  have ha : L X ≤ 6 * Real.log x := by
    have h : 3*X ≤ x^6 := by
      calc
        _ ≤ 2^5 * x := by linarith [hx.1]
        _ ≤ x^5 * x := by gcongr
        _ = _ := by ring
    simpa [L, Real.log_pow] using Real.log_le_log (by linarith : 0 < 3*X) h
  have hb : Real.log x ≤ L X := Real.log_le_log hx0 (by linarith [hx.2] : x ≤ 3*X)
  let y := Real.log x * gap X
  have hy : 1/24 ≤ y := by
    rw [show y = Real.log x / (4 * L X) from (div_eq_mul_inv _ _).symm,
      le_div_iff₀ (by positivity)]
    linarith
  have hy' : y ≤ 1/4 := by
    rw [show y = Real.log x / (4 * L X) from (div_eq_mul_inv _ _).symm,
      div_le_iff₀ (by positivity)]
    linarith
  have he : (x:ℂ)^((gap X:ℂ)*I) = Complex.exp ((y:ℂ)*I) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx0.ne'), ← ofReal_log hx0.le,
      ← mul_assoc, ← ofReal_mul]
  rw [he]
  refine le_trans ?_ (le_trans (le_abs_self _) (abs_im_le_norm _))
  rw [sub_im,one_im,sub_zero,exp_ofReal_mul_I_im]
  have hsin := Real.mul_le_sin (by linarith : 0 ≤ y) (by linarith [Real.pi_gt_three])
  exact le_trans (by rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
                     linarith [Real.pi_lt_four]) hsin

/-- Translate the integral, then subtract. The translated phase factors out exactly. -/
theorem synth_translate {A : ℝ → ℂ} (d c : ℝ) (hi : Integrable A) (hx : 0 < x) :
    ((x:ℂ)^((d:ℂ)*I) - 1) * synth c A x =
      (x:ℂ)^((d:ℂ)*I) * synth c (A - fun t => A (t+d)) x := by
  have he : (x:ℂ)^((d:ℂ)*I) * synth c (fun t => A (t+d)) x = synth c A x := by
    unfold synth
    rw [mul_smul_comm, ← integral_const_mul]
    congr 1
    rw [← integral_add_right_eq_self
      (fun t : ℝ => A t * (x:ℂ)^((c:ℂ) + t * I)) d]
    apply integral_congr_ae
    filter_upwards with t
    rw [ofReal_add, add_mul, ← add_assoc, cpow_add _ ((d:ℂ)*I) (ofReal_ne_zero.mpr hx.ne')]
    ring
  rw [← Me.synth_sub c hi (hi.comp_add_right d) hx, mul_sub, he, sub_mul, one_mul]

theorem synth_difference {A : ℝ → ℂ} (hX : 8 ≤ X) (hi : Integrable A)
    (hx : x ∈ Icc (X/8) (2*X)) (hx' : 2 ≤ x) :
    ‖synth (line X) A x‖ ≤
      48 * (∫ t : ℝ, ‖A t - A (t + gap X)‖) * x^(line X) := by
  let B : ℝ → ℂ := A - fun t => A (t+gap X)
  have hx0 : 0 < x := by linarith
  have hh : ‖(x:ℂ)^((gap X:ℂ)*I)‖ = 1 := by
    simp [norm_cpow_eq_rpow_re_of_pos hx0]
  have he := congrArg norm (synth_translate (gap X) (line X) hi hx0)
  rw [norm_mul,norm_mul,hh,one_mul] at he
  have h := (mul_le_mul_of_nonneg_right (phase_separation hX hx hx')
    (norm_nonneg (synth (line X) A x))).trans (he.le.trans (norm_synth (A := B) hX hx))
  change 1 / 48 * _ ≤ (∫ t : ℝ, ‖A t - A (t + gap X)‖) * x^(line X) at h
  linarith only [h]

end
end GRHPillars.Sharp
