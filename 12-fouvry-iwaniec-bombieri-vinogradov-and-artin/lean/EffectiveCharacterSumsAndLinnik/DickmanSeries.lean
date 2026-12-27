import EffectiveCharacterSumsAndLinnik.DickmanFunction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

noncomputable def slopeCoeff : ℕ → ℝ
  | 0 => 0
  | i+1 => slopeCoeff i + (1 - (-1 : ℝ)^(i+1)) / (i+1)

noncomputable def slopePoly (n : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, slopeCoeff (i+1) * z^(i+1)

noncomputable def areaPoly (n : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, slopeCoeff (i+1) * (z^(i+2) / (↑(i+2) : ℝ))

noncomputable def logPoly (n : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, z^(i+1) / (i+1)

theorem slope_recurrence (n : ℕ) (z : ℝ) :
    (1-z) * slopePoly n z = logPoly n z - logPoly n (-z) - slopeCoeff n * z^(n+1) := by
  induction n with
  | zero => simp [slopePoly, logPoly, slopeCoeff]
  | succ n ih =>
    unfold slopePoly logPoly at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun i => z^(i+1) / ((i : ℝ)+1)),
      Finset.sum_range_succ (f := fun i => (-z)^(i+1) / ((i : ℝ)+1)), mul_add, ih,
      slopeCoeff, neg_pow, pow_succ z (n+1)]
    ring

theorem area_deriv (n : ℕ) (z : ℝ) : HasDerivAt (areaPoly n) (slopePoly n z) z := by
  unfold areaPoly slopePoly
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((hasDerivAt_pow (i+2) z).div_const (↑(i+2) : ℝ)).const_mul (slopeCoeff (i+1))
  rw [mul_div_cancel_left₀ _ (by positivity : (↑(i+2) : ℝ) ≠ 0)] at h
  exact h

noncomputable def coord (t : ℝ) : ℝ := 1 - 2/t

theorem coord_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt coord ((1-coord t)/t) t := by
  have h := (((hasDerivAt_const t (2:ℝ)).div (hasDerivAt_id' t) ht.ne').const_sub 1)
  convert h using 1
  · rfl
  unfold coord
  field_simp
  ring

theorem coord_bounds {t : ℝ} (ht : t ∈ Set.Icc (2:ℝ) 3) :
    0 ≤ coord t ∧ coord t ≤ 1/3 := by
  have h : 0 < t := by linarith [ht.1]
  unfold coord
  constructor <;> field_simp <;> linarith [ht.1, ht.2]

theorem log_approx (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (2:ℝ) 3) :
    |logPoly n (coord t) - logPoly n (-coord t) - Real.log (t-1)| ≤
      3 * (1/3:ℝ)^(n+1) := by
  obtain ⟨hl, hu⟩ := coord_bounds ht
  have e : Real.log (t-1) = Real.log (1- -coord t) - Real.log (1-coord t) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have hp : 0 < t := by linarith [ht.1]
    congr 1
    unfold coord
    field_simp
    ring
  have a := Real.abs_log_sub_add_sum_range_le (show |coord t| < 1 by
    rw [abs_of_nonneg hl]; linarith) n
  have b := Real.abs_log_sub_add_sum_range_le (show |(-coord t)| < 1 by
    rw [abs_neg, abs_of_nonneg hl]; linarith) n
  rw [abs_of_nonneg hl] at a
  rw [abs_neg, abs_of_nonneg hl] at b
  have hbound : coord t ^ (n+1) / (1-coord t) ≤ (1/3:ℝ)^(n+1) / (1-1/3) := by gcongr
  rw [show 1-(1:ℝ)/3 = 2/3 by norm_num] at hbound
  rw [e]
  unfold logPoly
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp a).1, (abs_le.mp a).2, (abs_le.mp b).1,
    (abs_le.mp b).2, hbound]

theorem area_error (n : ℕ) {C : ℝ} (hc : |slopeCoeff n| ≤ C) :
    |correction 3 - areaPoly n (1/3)| ≤ (3+C) * (1/3:ℝ)^(n+1) := by
  let f := fun t => correction t - areaPoly n (coord t)
  let g := fun t => delayTerm t - slopePoly n (coord t) * ((1-coord t)/t)
  have d (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t :=
    (correction_deriv t).fun_sub ((area_deriv n (coord t)).comp t (coord_deriv ht))
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope f g (by norm_num : (2:ℝ)<3)
    (fun t ht => (d t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => d t (by linarith [ht.1]))
  have a : f 2 = 0 := by
    simp only [f, correction_zero (le_refl _), show coord 2 = 0 by norm_num [coord]]
    simp [areaPoly]
  have b : f 3 = correction 3 - areaPoly n (1/3) := by
    simp only [f, show coord 3 = 1/3 by norm_num [coord]]
  rw [a, b, sub_zero, show (3:ℝ)-2=1 by norm_num, div_one] at h
  have ht' : t ∈ Set.Icc (2:ℝ) 3 := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨hl, hu⟩ := coord_bounds ht'
  have e : g t = (Real.log (t-1) - (1-coord t)*slopePoly n (coord t))/t := by
    unfold g delayTerm
    rw [max_eq_right ht.1.le, max_eq_right (by linarith [ht.1] : 1 ≤ t-1)]
    ring
  have hp : 0 < t := by linarith [ht.1]
  rw [← h, e, abs_div, abs_of_pos hp]
  apply le_trans (div_le_self (abs_nonneg _) (by linarith [ht.1] : 1 ≤ t))
  rw [slope_recurrence, sub_sub_eq_add_sub, add_comm (Real.log _), add_sub_assoc,
    add_comm (slopeCoeff n * _), add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_sub_comm]
    exact log_approx n ht'
  · rw [abs_mul, abs_pow, abs_of_nonneg hl]
    exact mul_le_mul hc (pow_le_pow_left₀ hl hu _) (by positivity) ((abs_nonneg _).trans hc)

end EffectiveCharacterSumsAndLinnik
