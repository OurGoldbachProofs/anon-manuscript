module

/- Adapts GRHDeep.BinaryEnergy (Apache-2.0). Use the exact two quadratic
   moments of the taper in Cauchy–Schwarz on the physical interval. -/
public import GRHCanon.TernaryProfile
public import GRHDeep.BinaryThree

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHDeep.Weighted MeasureTheory Set
open scoped Classical

variable {N : ℕ}

theorem taper_square (hN : 16 ≤ N) :
    (∫ x in Ioc (N:ℝ) (6*N), ‖taper N x‖^2) = 25/24 * N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let F := fun x : ℝ => ((25*(N:ℝ)^2/3)*(x-N)^3 - (5*N/2)*(x-N)^4 +
    (x-N)^5/5) / (100*(N:ℝ)^4)
  have hd (x : ℝ) : HasDerivAt F (‖taper N x‖^2) x := by
    have h := (hasDerivAt_id' x).sub_const (N:ℝ)
    have h' := (((((h.pow 3).const_mul (25*(N:ℝ)^2/3)).sub
      ((h.pow 4).const_mul (5*(N:ℝ)/2))).add
      ((h.pow 5).div_const 5)).div_const (100*(N:ℝ)^4))
    rw [taper,Complex.norm_real,Real.norm_eq_abs,sq_abs, weight]
    convert h' using 1
    push_cast
    ring
  rw [← intervalIntegral.integral_of_le (by linarith : (N:ℝ) ≤ 6*N),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (((base_taper hN).continuous.norm.pow 2).intervalIntegrable _ _)]
  unfold F
  field_simp
  ring

theorem slope_square (hN : 16 ≤ N) :
    (∫ x in Ioc (N:ℝ) (6*N), ‖slope N x‖^2) = 5/(12*N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let F := fun x : ℝ => (2*x-7*N)^3 / (600*(N:ℝ)^4)
  have hd (x : ℝ) : HasDerivAt F (‖slope N x‖^2) x := by
    have h := ((hasDerivAt_id' x).const_mul 2).sub_const (7*(N:ℝ))
    rw [GRHDeep.Weighted.slope,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    convert ((h.pow 3).div_const (600*(N:ℝ)^4)) using 1
    push_cast
    ring
  rw [← intervalIntegral.integral_of_le (by linarith : (N:ℝ) ≤ 6*N),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (((base_taper hN).cont.norm.pow 2).intervalIntegrable _ _)]
  unfold F
  field_simp
  ring

theorem arc_point {a b A R : ℝ} {v f : ℝ → ℂ} (β : ℝ)
    (hv : Continuous v)
    (hv2 : (∫ x in Ioc a b, ‖v x‖^2) = A)
    (hi : IntegrableOn f (Icc a b))
    (hs : IntegrableOn (fun x => ‖f x‖^2) (Ioc a b))
    (he : (∫ x in Ioc a b, ‖f x‖^2) ≤ R) :
    ‖arc a b (v*f) β‖^2 ≤ A*R := by
  have hv' : MemLp v 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr
      ((hv.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hf : MemLp f 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq_norm (hi.mono_set Ioc_subset_Icc_self).aestronglyMeasurable).mpr hs
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun x => norm_nonneg (v x)))
    (Filter.Eventually.of_forall (fun x => norm_nonneg (f x)))
    (by norm_num; exact hv'.norm) (by norm_num; exact hf.norm)
      (μ := volume.restrict (Ioc a b))
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at h
  have hm : ‖arc a b (v*f) β‖ ≤ ∫ x in Ioc a b, ‖v x‖ * ‖f x‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul,Pi.mul_apply,wave_unit,one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hm.trans h) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)), hv2]
  exact mul_le_mul_of_nonneg_left he (hv2 ▸ integral_nonneg (fun _ => sq_nonneg _))

theorem rate_square {β Δ : ℝ} (hβ : |β| ≤ Δ) : ‖rate β‖^2 ≤ 40*Δ^2 := by
  rw [rate, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, Complex.norm_ofNat,
    mul_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (by positivity)
    (by linarith [Real.pi_lt_d2] : 2 * Real.pi ≤ 63/10) 2).trans (by norm_num))
    (pow_le_pow_left₀ (abs_nonneg _) hβ _) (sq_nonneg _) (by norm_num)

lemma three_sq (x y z : ℂ) :
    ‖x-y-z‖^2 ≤ 3*(‖x‖^2 + ‖y‖^2 + ‖z‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add_left (norm_sub_le x y) _)) 2).trans ?_
  linarith only [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖y‖-‖z‖),sq_nonneg (‖z‖-‖x‖)]

end
end GRHCanon.Ternary
