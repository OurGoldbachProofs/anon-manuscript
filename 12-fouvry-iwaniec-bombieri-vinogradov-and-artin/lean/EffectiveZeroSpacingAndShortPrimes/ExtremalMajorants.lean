import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

noncomputable def poissonLine (a x : ℝ) := a / (a^2 + x^2)

noncomputable def bandPoisson (e D a x : ℝ) :=
  poissonLine a x * ((Real.cosh (a*D) - Real.cos (D*x)) / (Real.cosh (a*D) + e))

theorem band_sandwich (D a x : ℝ) (hd : 0 < D) (ha : 0 < a) :
    0 ≤ bandPoisson 1 D a x ∧ bandPoisson 1 D a x ≤ poissonLine a x ∧
      poissonLine a x ≤ bandPoisson (-1) D a x := by
  have A := Real.one_lt_cosh.mpr (mul_pos ha hd).ne'
  have B : 0 < Real.cosh (a*D) + (-1) := by linarith
  have C : 0 < Real.cosh (a*D) + 1 := by linarith
  have h : 0 ≤ poissonLine a x := by unfold poissonLine; positivity
  unfold bandPoisson
  refine ⟨mul_nonneg h (div_nonneg (by linarith [Real.cos_le_one (D*x)]) C.le), ?_, ?_⟩
  · apply mul_le_of_le_one_right h
    rw [div_le_iff₀ C]
    linarith [Real.neg_one_le_cos (D*x)]
  · apply le_mul_of_one_le_right h
    rw [le_div_iff₀ B]
    linarith [Real.cos_le_one (D*x)]

theorem band_contact (D a x e : ℝ) (hd : 0 < D) (ha : 0 < a)
    (he : -1 ≤ e) (hx : Real.cos (D*x) = -e) :
    bandPoisson e D a x = poissonLine a x := by
  have A := Real.one_lt_cosh.mpr (mul_pos ha hd).ne'
  rw [bandPoisson, hx, sub_neg_eq_add, div_self (by linarith : Real.cosh (a*D) + e ≠ 0),
    mul_one]

noncomputable def poissonSpectrum (e D a t : ℝ) :=
  Real.sinh (a * (D-t)) / (Real.cosh (a*D) + e)

theorem poisson_integral (a D x : ℝ) (ha : 0 < a) :
    (∫ t in (0 : ℝ)..D, Real.sinh (a * (D-t)) * Real.cos (t*x)) =
      poissonLine a x * (Real.cosh (a*D) - Real.cos (D*x)) := by
  have hz : a^2 + x^2 ≠ 0 := by positivity
  let G := fun t => (x * Real.sinh (a*(D-t)) * Real.sin (t*x) -
    a * Real.cosh (a*(D-t)) * Real.cos (t*x)) / (a^2+x^2)
  have h (t : ℝ) : HasDerivAt G (Real.sinh (a * (D-t)) * Real.cos (t*x)) t := by
    have u := ((hasDerivAt_id' t).const_sub D).const_mul a
    have v := (hasDerivAt_id' t).mul_const x
    convert ((((u.sinh.const_mul x).mul v.sin).sub
      ((u.cosh.const_mul a).mul v.cos)).div_const (a^2+x^2)) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [G, poissonLine]
  ring

theorem band_synthesis (e D a x : ℝ) (ha : 0 < a) :
    bandPoisson e D a x =
      ∫ t in (0 : ℝ)..D, poissonSpectrum e D a t * Real.cos (t*x) := by
  simp only [poissonSpectrum, div_mul_eq_mul_div, intervalIntegral.integral_div]
  rw [poisson_integral a D x ha, bandPoisson, mul_div_assoc]

noncomputable def logWindow (e D l x : ℝ) :=
  ∫ a in l..2, 2 * bandPoisson e D a x

noncomputable def logKernel (l x : ℝ) := Real.log ((4 + x^2) / (l^2+x^2))

theorem log_integral (l x : ℝ) (hl : 0 < l) (hu : l ≤ 2) :
    (∫ a in l..2, 2 * poissonLine a x) = logKernel l x := by
  have h (a : ℝ) (ha : a ∈ Set.uIcc l 2) :
      HasDerivAt (fun y => Real.log (y^2+x^2)) (2 * poissonLine a x) a := by
    rw [Set.uIcc_of_le hu] at ha
    have he := hl.trans_le ha.1
    have hh : HasDerivAt (fun y : ℝ => y^2 + x^2) (2*a) a := by
      convert ((hasDerivAt_id' a).pow 2).add_const (x^2) using 1
      ring
    convert hh.log (by positivity) using 1
    unfold poissonLine
    ring
  have hi : ContinuousOn (fun a => 2 * poissonLine a x) (Set.uIcc l 2) := by
    rw [Set.uIcc_of_le hu]
    unfold poissonLine
    have hn : ∀ a ∈ Set.Icc l (2 : ℝ), a^2+x^2 ≠ 0 := by
      intro a ha
      have h := hl.trans_le ha.1
      positivity
    fun_prop (disch := exact hn)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi.intervalIntegrable,
    logKernel, Real.log_div (by positivity) (by positivity)]
  norm_num

theorem band_continuous (e D l x : ℝ) (he : -1 ≤ e) (hd : 0 < D)
    (hl : 0 < l) (hu : l ≤ 2) :
    ContinuousOn (fun a => 2 * bandPoisson e D a x) (Set.uIcc l 2) := by
  rw [Set.uIcc_of_le hu]
  unfold bandPoisson poissonLine
  have hn : ∀ a ∈ Set.Icc l (2 : ℝ), a^2+x^2 ≠ 0 := by
    intro a ha
    have h := hl.trans_le ha.1
    positivity
  have hm : ∀ a ∈ Set.Icc l (2 : ℝ), Real.cosh (a*D) + e ≠ 0 := by
    intro a ha
    have h := Real.one_lt_cosh.mpr (mul_pos (hl.trans_le ha.1) hd).ne'
    linarith
  fun_prop (disch := first | exact hn | exact hm)

theorem log_sandwich (D l x : ℝ) (hd : 0 < D) (hl : 0 < l) (hu : l ≤ 2) :
    0 ≤ logWindow 1 D l x ∧ logWindow 1 D l x ≤ logKernel l x ∧
      logKernel l x ≤ logWindow (-1) D l x := by
  have hi : ContinuousOn (fun a => 2 * poissonLine a x) (Set.uIcc l 2) := by
    rw [Set.uIcc_of_le hu]
    unfold poissonLine
    have hn : ∀ a ∈ Set.Icc l (2 : ℝ), a^2+x^2 ≠ 0 := by
      intro a ha
      have h := hl.trans_le ha.1
      positivity
    fun_prop (disch := exact hn)
  rw [← log_integral l x hl hu]
  have u := (band_continuous 1 D l x (by norm_num) hd hl hu).intervalIntegrable (μ := MeasureTheory.volume)
  have v := (band_continuous (-1) D l x le_rfl hd hl hu).intervalIntegrable (μ := MeasureTheory.volume)
  refine ⟨intervalIntegral.integral_nonneg hu (fun a h => ?_),
    intervalIntegral.integral_mono_on hu u hi.intervalIntegrable (fun a h => ?_),
    intervalIntegral.integral_mono_on hu hi.intervalIntegrable v (fun a h => ?_)⟩
  · exact mul_nonneg (by norm_num) (band_sandwich D a x hd (hl.trans_le h.1)).1
  · exact mul_le_mul_of_nonneg_left (band_sandwich D a x hd (hl.trans_le h.1)).2.1
      (by norm_num)
  · exact mul_le_mul_of_nonneg_left (band_sandwich D a x hd (hl.trans_le h.1)).2.2
      (by norm_num)

noncomputable def logSpectrum (e D l t : ℝ) :=
  if |t| ≤ D then ∫ a in l..2, 2 * poissonSpectrum e D a |t| else 0

theorem spectral_edge (e D l t : ℝ) (h : D < |t|) : logSpectrum e D l t = 0 :=
  ite_eq_right (not_le_of_gt h)

theorem log_synthesis (e D l x : ℝ) (he : -1 ≤ e) (hd : 0 < D)
    (hl : 0 < l) (hu : l ≤ 2) :
    logWindow e D l x = ∫ t in (0 : ℝ)..D, logSpectrum e D l t * Real.cos (t*x) := by
  let f := fun a t => 2 * poissonSpectrum e D a t * Real.cos (t*x)
  have hc : ContinuousOn (Function.uncurry f) (Set.Icc l 2 ×ˢ Set.Icc 0 D) := by
    change ContinuousOn (fun p : ℝ × ℝ => 2 * (Real.sinh (p.1 * (D-p.2)) /
      (Real.cosh (p.1*D) + e)) * Real.cos (p.2*x)) _
    refine (continuousOn_const.mul (ContinuousOn.div₀ (f := fun p : ℝ × ℝ => Real.sinh (p.1*(D-p.2))) (g := fun p => Real.cosh (p.1*D) + e) (by fun_prop) (by fun_prop) ?_)).mul
      (by fun_prop)
    intro p hp
    have h := Real.one_lt_cosh.mpr (mul_pos (hl.trans_le hp.1.1) hd).ne'
    linarith
  have hswap : (∫ a in l..2, ∫ t in (0 : ℝ)..D, f a t) =
      ∫ t in (0 : ℝ)..D, ∫ a in l..2, f a t := by
    simp only [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hd.le]
    apply MeasureTheory.integral_integral_swap
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  refine Eq.trans ?_ (hswap.trans ?_)
  · apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le hu] at ha
    simp only [f, band_synthesis e D a x (hl.trans_le ha.1), mul_assoc,
      intervalIntegral.integral_const_mul]
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hd.le] at ht
    simp only [logSpectrum, abs_of_nonneg ht.1, ite_eq_left ht.2, f,
      intervalIntegral.integral_mul_const]

end EffectiveZeroSpacingAndShortPrimes
