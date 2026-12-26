import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CapRationalFactors

/-- On a circle of radius one the squared moduli agree. -/
theorem disk_identity (r t q : ℝ) :
    (1 - 2*q*t + q^2*r) - (r - 2*q*t + q^2) = (1-q^2)*(1-r) := by
  ring

/-- The constant-sign branch above the last zero increases. -/
theorem cap_order (u v q : ℝ) (hu : u ≤ v) (hq : q^2 ≤ 1) :
    (u - q)*(1-q*v) ≤ (v-q)*(1-q*u) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hq)]

/-- The sign of the second derivative of the log absolute value,
after clearing the squared denominator and dividing by two. -/
theorem curvature (u q : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) (hq : 0 ≤ q)
    (hb : q ≤ 1) :
    q*(1+q*u)*(u-q)^2 ≤ (u+q)*(1-q*u)^2 := by
  have hq2 := mul_self_le_mul_self hq hb
  have hu2 := mul_self_le_mul_self hu hv
  have h1 : 0 ≤ 1-q^2 := by nlinarith only [hq2]
  have h2 : 0 ≤ 1-u^2 := by nlinarith only [hu2]
  have h3 := mul_nonneg (mul_nonneg hq h1) h2
  have h4 := mul_nonneg (mul_nonneg hu h1) (sq_nonneg (1-q))
  have h5 := mul_nonneg (mul_nonneg (mul_nonneg hu hq) h1) (sub_nonneg.mpr hv)
  linarith only [h3,h4,h5]

/-- Turning an integral budget and a norm cost into a simultaneous short range. -/
theorem scaling (r a b : ℝ) (hr : 0 < r) (ha : r < a)
    (hb : 0 < b) (h : b < a) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t*b < r ∧ r < t*a := by
  have hp := hr.trans ha
  have hlow : r/a < 1 := (div_lt_one hp).mpr ha
  have hhigh : r/a < r/b := div_lt_div_of_pos_left hr hb h
  let t := (r/a + min 1 (r/b))/2
  have hmin : r/a < min 1 (r/b) := lt_min hlow hhigh
  have ht : r/a < t := by unfold t; linarith only [hmin]
  have ht' : t < min 1 (r/b) := by unfold t; linarith only [hmin]
  exact ⟨t, (div_pos hr hp).trans ht, (ht'.trans_le (min_le_left _ _)).le,
    (lt_div_iff₀ hb).mp (ht'.trans_le (min_le_right _ _)), (div_lt_iff₀ hp).mp ht⟩

end CapRationalFactors
#print axioms CapRationalFactors.disk_identity
#print axioms CapRationalFactors.cap_order
#print axioms CapRationalFactors.curvature
#print axioms CapRationalFactors.scaling
