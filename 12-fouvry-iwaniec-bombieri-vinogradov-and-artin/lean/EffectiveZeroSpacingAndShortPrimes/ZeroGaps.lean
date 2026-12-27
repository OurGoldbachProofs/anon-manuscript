import EffectiveZeroSpacingAndShortPrimes.ZeroSpacingInterfaces
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

noncomputable def gapWeight (n : ℕ) (a x : ℝ) := x^n * (1 + a * (1 - x))

noncomputable def correction (n : ℕ) (a r θ c : ℝ) :=
  2 * r * θ * c * ∫ x in (0 : ℝ)..1,
    gapWeight n a x * Real.sinc (Real.pi * θ * c * (1 - x))

noncomputable def lowerMoment (n : ℕ) (a b : ℝ) :=
  (1 + a) * (1 - b) / (n + 1 : ℝ) +
  (2 * b * (1 + a) - a * (1 - b)) / (n + 2 : ℝ) -
  (b * (1 + a) + 2 * a * b) / (n + 3 : ℝ) + a * b / (n + 4 : ℝ)

theorem beta_area (n : ℕ) (a b : ℝ) :
    (∫ x in (0 : ℝ)..1, gapWeight n a x * (1 - b * (1 - x)^2)) = lowerMoment n a b := by
  have eq (x : ℝ) : gapWeight n a x * (1 - b * (1 - x)^2) =
      ((1 + a) * (1 - b)) * x^n +
      (2 * b * (1 + a) - a * (1 - b)) * x^(n+1) -
      (b * (1 + a) + 2 * a * b) * x^(n+2) + (a * b) * x^(n+3) := by
    simp only [gapWeight, pow_add]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow, Nat.add_one_ne_zero,
      ne_eq, not_false_eq_true, zero_pow, sub_zero, lowerMoment]
    push_cast
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem sinc_floor (x : ℝ) (h : 0 ≤ x) : 1 - x^2 / 6 ≤ Real.sinc x := by
  rcases h.eq_or_lt with e | e
  · simp [← e]
  rw [Real.sinc_of_ne_zero e.ne', le_div_iff₀ e]
  linarith [Real.sin_ge_sub_cube e.le]

noncomputable def gapFloor (n : ℕ) (a r θ c : ℝ) :=
  2 * r * θ * c * lowerMoment n a ((3.15 * θ * c)^2 / 6)

theorem gap_certificate (n : ℕ) (a r θ c : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (ht : 0 ≤ θ) (hc : 0 ≤ c) : gapFloor n a r θ c ≤ correction n a r θ c := by
  unfold gapFloor correction
  rw [← beta_area]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact Continuous.intervalIntegrable (by unfold gapWeight; fun_prop) _ _
  · apply Continuous.intervalIntegrable
    exact (show Continuous (gapWeight n a) by unfold gapWeight; fun_prop).mul
      (Real.continuous_sinc.comp (by fun_prop))
  intro x hx
  have h0 := hx.1
  have h1 := sub_nonneg.mpr hx.2
  apply mul_le_mul_of_nonneg_left _ (by unfold gapWeight; positivity)
  refine le_trans ?_ (sinc_floor _ (by positivity))
  have hq : (Real.pi * θ * c * (1 - x))^2 ≤ (3.15 * θ * c * (1 - x))^2 := by
    gcongr
    exact Real.pi_lt_d2.le
  linarith

theorem large_test (small large c I : ℝ) (plus minus : ℕ → ℝ)
    (H : CoverageData small large c plus minus) (M : MixedLimit plus minus c I)
    (h : c - I < 1) : c ≤ large := by
  by_contra! e
  obtain ⟨n, h₁, h₂⟩ := ((H.1 e).and (M.1.eventually_lt_const h)).exists
  exact (not_lt.mpr h₁) h₂

theorem small_test (small large c I : ℝ) (plus minus : ℕ → ℝ)
    (H : CoverageData small large c plus minus) (M : MixedLimit plus minus c I)
    (h : 1 < c + I) : small ≤ c := by
  by_contra! e
  obtain ⟨n, h₁, h₂⟩ := ((H.2 e).and (M.2.eventually_const_lt h)).exists
  exact (not_lt.mpr h₁) h₂

theorem gap_large (small large : ℝ) (plus minus : ℕ → ℝ)
    (H : CoverageData small large (5 / 2) plus minus)
    (M : MixedLimit plus minus (5 / 2) (correction 10 (9 / 2) 3 1 (5 / 2))) :
    5 / 2 ≤ large := by
  apply large_test _ _ _ _ _ _ H M
  have h := gap_certificate 10 (9 / 2) 3 1 (5 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [gapFloor, lowerMoment] at h
  linarith

theorem gap_small (small large : ℝ) (plus minus : ℕ → ℝ)
    (H : CoverageData small large (13 / 25) plus minus)
    (M : MixedLimit plus minus (13 / 25) (correction 1 0 1 1 (13 / 25))) :
    small ≤ 13 / 25 := by
  apply small_test _ _ _ _ _ _ H M
  have h := gap_certificate 1 0 1 1 (13 / 25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [gapFloor, lowerMoment] at h
  linarith

theorem narrow_band (θ c : ℝ) (ht : 0 < θ) (hu : θ ≤ 1) (ha : 9 / 10 ≤ c)
    (hb : c ≤ 11 / 10) : θ / 10 < correction 1 0 1 θ c := by
  have hc : 0 ≤ c := by linarith
  have h := gap_certificate 1 0 1 θ c le_rfl zero_le_one ht.le hc
  have q : (3.15 * θ * c)^2 ≤ (3.15 * 1 * (11 / 10))^2 := by gcongr
  have t : 1 / 4 < lowerMoment 1 0 ((3.15 * θ * c)^2 / 6) := by
    norm_num [lowerMoment]
    linarith
  apply lt_of_lt_of_le _ h
  unfold gapFloor
  have hcpos : 0 < c := by linarith
  have l := mul_lt_mul_of_pos_left t (show 0 < 2 * 1 * θ * c by positivity)
  nlinarith [mul_le_mul_of_nonneg_left ha ht.le]

theorem degree_large (small large θ : ℝ) (ht : 0 < θ) (hu : θ ≤ 1)
    (plus minus : ℕ → ℝ) (H : CoverageData small large (1 + θ / 10) plus minus)
    (M : MixedLimit plus minus (1 + θ / 10) (correction 1 0 1 θ (1 + θ / 10))) :
    1 + θ / 10 ≤ large := by
  apply large_test _ _ _ _ _ _ H M
  linarith [narrow_band θ (1 + θ / 10) ht hu (by linarith) (by linarith)]

theorem degree_small (small large θ : ℝ) (ht : 0 < θ) (hu : θ ≤ 1)
    (plus minus : ℕ → ℝ) (H : CoverageData small large (1 - θ / 10) plus minus)
    (M : MixedLimit plus minus (1 - θ / 10) (correction 1 0 1 θ (1 - θ / 10))) :
    small ≤ 1 - θ / 10 := by
  apply small_test _ _ _ _ _ _ H M
  linarith [narrow_band θ (1 - θ / 10) ht hu (by linarith) (by linarith)]

end EffectiveZeroSpacingAndShortPrimes
