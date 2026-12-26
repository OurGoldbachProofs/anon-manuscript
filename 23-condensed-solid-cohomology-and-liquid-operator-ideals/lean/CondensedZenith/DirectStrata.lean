import CondensedZenith.DirectBudget

/-! Budget test for an empirical Bernstein estimate on one rank stratum.
Only the error at injective inputs is charged. -/

noncomputable section
namespace CondensedZenith.Strata

/-- Units are the restriction dimension. The target has width seven fourths. -/
def sample (a z e k : ℝ) := 1 + e + 2*k + z^2/2 - a*z*(z+e)

def fluctuation (z e k : ℝ) := 7/4 - k + z^2/2 - z*(z+e)/2

def rare (z k : ℝ) := 7/4 - 2*k + z^2/2

theorem small_defect {a z e : ℝ} (ha : a ≤ 3/7) (hz : 0 ≤ z) (he : 0 ≤ e)
    (h : z ≤ 7/10) (k : ℝ) :
    3 * (3/2:ℝ) ≤ sample a z e k + 2*fluctuation z e k := by
  have h₁ := mul_le_mul_of_nonneg_right ha (mul_nonneg hz (add_nonneg hz he))
  have h₂ := mul_le_mul_of_nonneg_right h he
  unfold sample fluctuation
  linarith only [h₁,h₂,sq_nonneg z]

theorem large_defect {a z e : ℝ} (ha : a ≤ 3/7) (hz : z ≤ 1) (he : 0 ≤ e)
    (h : 7/10 ≤ z) (k : ℝ) :
    2 * (3/2:ℝ) + 3/100 ≤ sample a z e k + rare z k := by
  have hz' : 0 ≤ z := by linarith
  have h₁ := mul_le_mul_of_nonneg_right ha (mul_nonneg hz' (add_nonneg hz' he))
  have h₂ := mul_le_mul_of_nonneg_right hz he
  have h₃ := mul_self_le_mul_self (by norm_num) h
  unfold sample rare
  linarith only [h₁,h₂,h₃,he]

theorem price (a z e k : ℝ) (ha : a ≤ 3/7) (hz : 0 ≤ z) (hu : z ≤ 1) (he : 0 ≤ e) :
    3/2 ≤ max (sample a z e k) (max (fluctuation z e k) (rare z k)) := by
  rcases le_total z (7/10) with h|h
  · have hh := small_defect ha hz he h k
    rcases le_total (sample a z e k) (3/2) with hq|hq
    · exact le_max_of_le_right (le_max_of_le_left (by linarith only [hh,hq]))
    exact le_max_of_le_left hq
  have hh := large_defect ha hu he h k
  rcases le_total (sample a z e k) (3/2) with hq|hq
  · exact le_max_of_le_right (le_max_of_le_right (by linarith only [hh,hq]))
  exact le_max_of_le_left hq

theorem critical (a z e k n : ℝ) (ha : a ≤ 3/7) (hz : 0 ≤ z) (hu : z ≤ 1) (he : 0 ≤ e) :
    4/7 * (n*(7/4)) ≤ (n-1) - 1/2 +
      max (sample a z e k) (max (fluctuation z e k) (rare z k)) := by
  linarith only [price a z e k ha hz hu he]

end CondensedZenith.Strata
