import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ResidueTilt

/-- The penalty at a tilted interior solution is quadratic in its displacement. -/
theorem shift_identity {a u b h : ℝ} (h₁ : 0 < a*u+b) (h₂ : 0 < a*u+b-h) :
    (a*u+b)*u*(1/(a*u+b-h) - 1/(a*u+b))^2 =
      u*h^2 / ((a*u+b)*(a*u+b-h)^2) := by
  field_simp
  ring

/-- Tangent to one inverse square, with denominator as the independent variable. -/
theorem tangent {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (3*t-2*x)/t^3 ≤ 1/x^2 := by
  have h := mul_nonneg (sq_nonneg (t-x)) (show 0 ≤ t+2*x by positivity)
  field_simp
  linarith only [h]

/-- A common slope for distinct affine denominators. -/
theorem common_slope {c u a b l : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hu : 0 ≤ u) (ha : a ≤ c^3) (hd : 0 < a*u+b) :
    ((3*c*l - 2*b)/c^3 - 2*u)/l^3 ≤ 1/(a*u+b)^2 := by
  apply le_trans _ (tangent hd (mul_pos hc hl))
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ha hu]

/-- Simultaneous old-coordinate exclusion does not require independence of the bad set. -/
theorem layered_credit {excess cost slope center d bad width : ℝ}
    (h : center ≤ d) (hw : 0 ≤ width) (hs : width ≤ slope)
    (hc : cost + slope*(d-center) ≤ excess) :
    cost + width*(1-center-bad) ≤ excess + width*max 0 (1-d-bad) := by
  have gg := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)
  have hh := mul_le_mul_of_nonneg_left (le_max_right 0 (1-d-bad)) hw
  linarith only [gg, hh, hc]

/-- Transferring a bound after both distributions have been padded. -/
theorem padding {r r' s s' i j c a u : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hid : r' = a*r) (h : s-s' ≤ i-u) :
    r' + a*c*(j-s') ≤ a*(r+c*(i-s)) + a*c*(j-u) := by
  linarith only [hid, mul_le_mul_of_nonneg_left h (mul_nonneg ha hc)]

end ResidueTilt

#print axioms ResidueTilt.shift_identity
#print axioms ResidueTilt.tangent
#print axioms ResidueTilt.common_slope
#print axioms ResidueTilt.layered_credit
#print axioms ResidueTilt.padding
