import EffectiveZeroSpacingAndShortPrimes.AlternativeHypothesis
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

attribute [local instance] period_pos

noncomputable def gueDensity (x : ℝ) : ℂ := 1 - (Real.sinc (Real.pi * x) : ℂ)^2

theorem sample_recovery (h : ℝ → ℂ) (f : C(AddCircle (2 : ℝ), ℂ))
    (hc : Continuous h) (hi : MeasureTheory.Integrable h)
    (hj : MeasureTheory.Integrable (FourierTransform.fourier h))
    (hs : ∀ x : ℝ, 1 ≤ |x| → FourierTransform.fourier h x = 0)
    (hr : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, f (x : AddCircle (2 : ℝ)) = FourierTransform.fourier h x)
    (n : ℤ) : halfSample f n = h (-(n / 2 : ℝ)) := by
  have hv := congrFun (hc.fourierInv_fourier_eq hi hj) (-(n / 2 : ℝ))
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, Real.fourier_real_eq_integral_exp_smul] at hv
  rw [sample_integral, ← hv, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine Eq.trans ?_ (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioc (-1 : ℝ) 1) ?_)
  · apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [hr x hx, smul_eq_mul]
    push_cast
    ring_nf
  · intro x hx
    have hge : 1 ≤ |x| := by
      by_contra! e
      exact hx ⟨(abs_lt.mp e).1, (abs_lt.mp e).2.le⟩
    simp [hs x hge]

theorem gue_pair (h : ℝ → ℂ) (f : C(AddCircle (2 : ℝ), ℂ))
    (hc : Continuous h) (hi : MeasureTheory.Integrable h)
    (hr : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, f (x : AddCircle (2 : ℝ)) = FourierTransform.fourier h x) :
    f 0 - tentMean f = ∫ y, h y * gueDensity y := by
  let E := Set.Ioc (-1 : ℝ) 1
  let g := fun x y : ℝ => tent x * Complex.exp (↑(-2 * Real.pi * y * x) * Complex.I) * h y
  have ht : MeasureTheory.IntegrableOn tent E :=
    (show Continuous tent by unfold tent; fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg : MeasureTheory.Integrable (Function.uncurry g)
      ((MeasureTheory.volume.restrict E).prod MeasureTheory.volume) := by
    refine (ht.norm.mul_prod hi.norm).mono' (Continuous.aestronglyMeasurable ?_) ?_
    · change Continuous (fun p : ℝ × ℝ =>
        tent p.1 * Complex.exp (↑(-2 * Real.pi * p.2 * p.1) * Complex.I) * h p.2)
      unfold tent
      fun_prop
    · apply Filter.Eventually.of_forall
      intro p
      simp only [g, Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have hf : tentMean f = ∫ y, ∫ x in E, g x y := by
    rw [← MeasureTheory.integral_integral_swap hg]
    change (∫ x in (-1 : ℝ)..1, tent x * f (x : AddCircle (2 : ℝ))) = _
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [hr x hx, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, g, mul_assoc,
      MeasureTheory.integral_const_mul]
  have hz := hr 0 (by constructor <;> norm_num)
  rw [Real.fourier_real_eq_integral_exp_smul] at hz
  simp only [QuotientAddGroup.mk_zero, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_smul] at hz
  rw [hz, hf, ← MeasureTheory.integral_sub (g := fun y => ∫ x in E, g x y) hi hg.integral_prod_right]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have e : (∫ x in E, g x y) = ((Real.sinc (Real.pi * y) : ℂ)^2) * h y := by
    unfold g
    rw [MeasureTheory.integral_mul_const]
    apply congrArg (· * h y)
    have q := tent_fourier (2 * (-(Real.pi * y)))
    rw [tent_sinc, Real.sinc_neg, Complex.ofReal_pow,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at q
    refine Eq.trans ?_ q
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro x _
    push_cast
    ring_nf
  change h y - (∫ x in E, g x y) = h y * gueDensity y
  rw [e, gueDensity]
  ring

theorem alternative_hypothesis (h : ℝ → ℂ) (hc : Continuous h)
    (hi : MeasureTheory.Integrable h) (hc' : Continuous (FourierTransform.fourier h))
    (hj : MeasureTheory.Integrable (FourierTransform.fourier h))
    (hs : ∀ x : ℝ, 1 ≤ |x| → FourierTransform.fourier h x = 0)
    (ha : Summable (fun n : ℤ => h (n / 2))) :
    HasSum (fun n : ℤ => (combMass n : ℂ) * h (n / 2)) (∫ y, h y * gueDensity y) := by
  have he : FourierTransform.fourier h (-1) = FourierTransform.fourier h (-1 + 2) := by
    rw [hs _ (by norm_num), hs _ (by norm_num)]
  let f : C(AddCircle (2 : ℝ), ℂ) := ⟨AddCircle.liftIoc 2 (-1) (FourierTransform.fourier h),
    AddCircle.liftIoc_continuous he hc'.continuousOn⟩
  have hr : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, f (x : AddCircle (2 : ℝ)) =
      FourierTransform.fourier h x := by
    intro x hx
    exact AddCircle.liftIoc_coe_apply (f := FourierTransform.fourier h) (p := (2 : ℝ))
      ⟨hx.1, by linarith [hx.2]⟩
  have hn := sample_recovery h f hc hi hj hs hr
  have hf : Summable (fourierCoeff f) := by
    apply (((Equiv.neg ℤ).summable_iff.mpr ha).mul_left (1/2 : ℂ)).congr
    intro n
    simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, neg_div, ← hn, halfSample]
    ring
  rw [← gue_pair h f hc hi hr, ← (Equiv.neg ℤ).hasSum_iff]
  apply (comb_pairing f hf).congr_fun
  intro n
  have he' : combMass (-n) = combMass n := by simp [combMass, deduction, tentValue]
  simp only [Function.comp_apply, Equiv.neg_apply, he', hn, Int.cast_neg, neg_div]

end EffectiveZeroSpacingAndShortPrimes
