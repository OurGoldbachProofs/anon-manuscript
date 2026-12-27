import EffectiveCharacterSumsAndLinnik.DickmanSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem log_two_interval : |Real.log 2 - 0.693147180559945309417| ≤ 2/10^21 := by
  have a := log_approx 46 (show (3:ℝ) ∈ Set.Icc 2 3 by constructor <;> norm_num)
  rw [show (3:ℝ)-1 = 2 by norm_num, abs_sub_comm] at a
  refine (abs_sub_le _ _ _).trans ((add_le_add_left a _).trans ?_)
  norm_num [coord, logPoly, Finset.sum_range_succ]

theorem log_ratio_interval : |Real.log (3/2) - 0.405465108108164381978| ≤ 2/10^21 := by
  have a := log_approx 46 (show (5/2:ℝ) ∈ Set.Icc 2 3 by constructor <;> norm_num)
  rw [show (5/2:ℝ)-1 = 3/2 by norm_num, abs_sub_comm] at a
  refine (abs_sub_le _ _ _).trans ((add_le_add_left a _).trans ?_)
  norm_num [coord, logPoly, Finset.sum_range_succ]

theorem correction_interval : |correction 3 - 0.147220676959241258302| ≤ 2/10^21 := by
  have a := area_error 46 (show |slopeCoeff 46| ≤ 6 by norm_num [slopeCoeff])
  refine (abs_sub_le _ _ _).trans ((add_le_add_left a _).trans ?_)
  norm_num [areaPoly, slopeCoeff, Finset.sum_range_succ]

theorem dickman_two :
    0.30685281944005469057 < dickman 2 ∧ dickman 2 < 0.30685281944005469060 := by
  rw [dickman_second (by norm_num : (1:ℝ)≤2) le_rfl]
  obtain ⟨h, k⟩ := abs_le.mp log_two_interval
  constructor <;> linarith

theorem dickman_three :
    0.04860838829113156689 < dickman 3 ∧ dickman 3 < 0.04860838829113156692 := by
  obtain ⟨a,b⟩ := abs_le.mp log_two_interval
  obtain ⟨c,d⟩ := abs_le.mp log_ratio_interval
  obtain ⟨e,f⟩ := abs_le.mp correction_interval
  rw [Real.log_div (by norm_num) (by norm_num)] at c d
  rw [dickman, max_eq_right (by norm_num : (1:ℝ)≤3)]
  constructor <;> linarith

theorem dickman_positive {u : ℝ} (hu : u ≤ 3) : 0 < dickman u := by
  rcases le_total u 2 with h | h
  · exact dickman_early_pos h
  have ht : 0 < dickman 3 := lt_trans (by norm_num) dickman_three.1
  exact lt_of_lt_of_le ht (dickman_decreases.antitoneOn ⟨by linarith, hu⟩
    ⟨by norm_num, le_rfl⟩ hu)

end EffectiveCharacterSumsAndLinnik
