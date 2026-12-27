import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

theorem weight_positive {t : ℝ} (ht : 0 < t) (h : t < 1) :
    0 < -Real.log t := neg_pos.mpr (Real.log_neg ht h)

noncomputable def logPrimitive (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ)^s / s^2 - (Real.log t : ℂ) * (t : ℂ)^s / s

theorem logPrimitive_deriv {s : ℂ} (hs : s ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logPrimitive s) (-(Real.log t : ℂ) * (t : ℂ)^(s-1)) t := by
  have d := hasDerivAt_ofReal_cpow_const ht.ne' hs
  have e := (d.div_const (s^2)).fun_sub
    ((((Real.hasDerivAt_log ht.ne').ofReal_comp).mul d).div_const s)
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  convert e using 1
  · rfl
  · rw [Complex.ofReal_inv, Complex.cpow_sub _ _ hn, Complex.cpow_one]
    field_simp
    ring

theorem log_mellin {s : ℂ} (hs : 0 < s.re) :
    Filter.Tendsto (fun a : ℝ => ∫ t in a..1, -(Real.log t : ℂ) * (t : ℂ)^(s-1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / s^2)) := by
  have hn : s ≠ 0 := by intro e; simp [e] at hs
  have hpow : Filter.Tendsto (fun t : ℝ => (t : ℂ)^s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have t : ContinuousAt (fun t : ℝ => t ^ s.re) 0 :=
      continuousAt_id.rpow_const (Or.inr hs.le)
    have ht : Filter.Tendsto (fun t : ℝ => t ^ s.re)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [Real.zero_rpow hs.ne'] using (t.continuousWithinAt (s := Set.Ioi 0)).tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (Complex.norm_cpow_eq_rpow_re_of_pos hx s).symm
  have hlog : Filter.Tendsto (fun t : ℝ => (Real.log t : ℂ) * (t : ℂ)^s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_log_mul_rpow_nhdsGT_zero hs).norm
    rw [norm_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hx) _)]
  have hprim : Filter.Tendsto (logPrimitive s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    unfold logPrimitive
    simpa using (hpow.div_const (s^2)).sub (hlog.div_const s)
  have hfinal := (tendsto_const_nhds (x := 1 / s^2)).sub hprim
  rw [sub_zero] at hfinal
  apply hfinal.congr'
  filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with a ha hu
  have p (t : ℝ) (ht : t ∈ Set.uIcc a 1) : 0 < t :=
    lt_of_lt_of_le ha ((Set.uIcc_of_le hu.2 ▸ ht : t ∈ Set.Icc a 1).1)
  have c : ContinuousOn (fun t : ℝ => -(Real.log t : ℂ) * (t : ℂ)^(s-1)) (Set.uIcc a 1) := by
    intro t ht
    have ht' := p t ht
    apply ContinuousAt.continuousWithinAt
    apply (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht'.ne')).neg.mul
    by_cases he : s-1 = 0
    · simp [he, continuousAt_const]
    · exact (hasDerivAt_ofReal_cpow_const ht'.ne' he).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => logPrimitive_deriv hn (p t ht)) c.intervalIntegrable]
  simp [logPrimitive]

theorem spectral_mass {s : ℂ} (hs : s.re = 1/2) :
    ‖1 / s^2‖ = 1 / (1/4 + s.im^2) := by
  rw [norm_div, norm_one, norm_pow, Complex.sq_norm, Complex.normSq_apply, hs]
  ring

theorem zero_domination {ι : Type} (S : Finset ι) (z phase : ι → ℂ)
    (h : ∀ i ∈ S, (z i).re = 1/2) (r : ℝ) (hp : ∀ i ∈ S, ‖phase i‖ = r) :
    ‖∑ i ∈ S, phase i * (1/(z i)^2)‖ ≤ r * ∑ i ∈ S, 1 / (1/4 + (z i).im^2) := by
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i hi => by rw [norm_mul, hp i hi, spectral_mass (h i hi)]

end EffectiveCharacterSumsAndLinnik
