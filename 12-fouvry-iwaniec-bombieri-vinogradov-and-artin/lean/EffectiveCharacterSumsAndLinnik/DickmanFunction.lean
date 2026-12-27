import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

noncomputable def delayTerm (t : ℝ) : ℝ :=
  Real.log (max 1 (t-1)) / max 2 t

noncomputable def correction (u : ℝ) : ℝ := ∫ t in (2 : ℝ)..u, delayTerm t

noncomputable def dickman (u : ℝ) : ℝ :=
  1 - Real.log (max 1 u) + correction u

theorem delay_continuous : Continuous delayTerm := by
  unfold delayTerm
  have hn : Continuous (fun t : ℝ => max 2 t) := continuous_const.max continuous_id
  have hl : Continuous (fun t : ℝ => Real.log (max 1 (t-1))) :=
    Continuous.log (by fun_prop) (fun t => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
  exact hl.div hn fun t => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _))

theorem correction_deriv (u : ℝ) : HasDerivAt correction (delayTerm u) u :=
  intervalIntegral.integral_hasDerivAt_right (delay_continuous.intervalIntegrable 2 u)
    delay_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter delay_continuous.continuousAt

theorem dickman_continuous : Continuous dickman := by
  unfold dickman
  exact (continuous_const.sub (Continuous.log (by fun_prop)
    (fun t => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))))).add
      (continuous_iff_continuousAt.mpr fun u => (correction_deriv u).continuousAt)

theorem correction_zero {u : ℝ} (h : u ≤ 2) : correction u = 0 := by
  unfold correction
  calc
    _ = ∫ _t in (2 : ℝ)..u, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_ge h] at ht
      simp [delayTerm, max_eq_left (show t - 1 ≤ 1 by linarith [ht.2])]
    _ = 0 := by simp

theorem dickman_unit {u : ℝ} (h : u ≤ 1) : dickman u = 1 := by
  simp [dickman, max_eq_left h, correction_zero (show u ≤ 2 by linarith)]

theorem dickman_second {u : ℝ} (h : 1 ≤ u) (h' : u ≤ 2) :
    dickman u = 1 - Real.log u := by
  rw [dickman, max_eq_right h, correction_zero h', add_zero]

theorem dickman_third {u : ℝ} (h : 2 ≤ u) :
    dickman u = 1 - Real.log u + ∫ t in (2 : ℝ)..u, Real.log (t-1) / t := by
  rw [dickman, max_eq_right (show 1 ≤ u by linarith), correction]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le h] at ht
  rw [delayTerm, max_eq_right ht.1, max_eq_right (show 1 ≤ t-1 by linarith [ht.1])]

theorem dickman_deriv {u : ℝ} (h : 1 < u) :
    HasDerivAt dickman (-(1 / u) + delayTerm u) u := by
  have v := ((Real.hasDerivAt_log (show u ≠ 0 by linarith)).const_sub 1).add (correction_deriv u)
  rw [one_div]
  apply v.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with t ht
  change 1 < t at ht
  simp [dickman, max_eq_right ht.le]

theorem dickman_delay {u : ℝ} (h : 1 < u) (hu : u ≤ 3) :
    u * deriv dickman u = -dickman (u-1) := by
  rw [(dickman_deriv h).deriv, dickman, correction_zero (show u-1 ≤ 2 by linarith), delayTerm]
  have hn : u ≠ 0 := by linarith
  rcases le_total u 2 with h2 | h2
  · rw [max_eq_left (show u-1 ≤ 1 by linarith), Real.log_one, zero_div]
    field_simp
    ring
  · rw [max_eq_right h2]
    field_simp
    ring

theorem dickman_early_pos {u : ℝ} (h : u ≤ 2) : 0 < dickman u := by
  rcases le_total u 1 with h1 | h1
  · rw [dickman_unit h1]
    norm_num
  rw [dickman_second h1 h]
  linarith [Real.log_le_log (by linarith : 0 < u) h, Real.log_two_lt_d9]

theorem dickman_decreases : StrictAntiOn dickman (Set.Icc 1 3) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) dickman_continuous.continuousOn
  rw [interior_Icc]
  intro u hu
  have e := dickman_delay hu.1 hu.2.le
  exact neg_of_mul_neg_right (e.trans_lt
    (neg_neg_of_pos (dickman_early_pos (by linarith [hu.2])))) (by linarith [hu.1])

end EffectiveCharacterSumsAndLinnik
