import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ResidueLoss

/-- Ratio of survival probabilities when a different unit is excluded. -/
theorem ratio {p : ℝ} (hp : 3 ≤ p) :
    (1-1/(p-2))/(1-1/(p-1)) = 1-1/(p-2)^2 := by
  have ha : 0 < p-2 := by linarith
  have hb : 0 < p-1 := by linarith
  have hc : 0 < 1-1/(p-1) := by
    rw [sub_pos, div_lt_iff₀ hb]
    linarith
  rw [div_eq_iff hc.ne']
  field_simp
  ring

theorem accumulate {x y u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 0 ≤ y)
    (h₁ : 1-u ≤ x) (h₂ : 1-v ≤ y) (h₃ : 0 ≤ x) :
    1-(u+v) ≤ x*y := by
  have hx : (1-u)*y ≤ x*y := mul_le_mul_of_nonneg_right h₁ h
  by_cases t : u ≤ 1
  · have hy := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr t)
    linarith only [hx, hy, mul_nonneg hu hv]
  · linarith only [t,hv,mul_nonneg h₃ h]

theorem complement {u good d e t : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (he : 0 ≤ e) (ht : u ≤ t) (hg : (1-d)*(1-e)*u ≤ good) :
    u-good ≤ (d+(1-d)*e)*t := by
  have h : 0 ≤ d+(1-d)*e := add_nonneg hd (mul_nonneg (sub_nonneg.mpr hd') he)
  linarith only [hg, mul_le_mul_of_nonneg_left ht h]

/-- Cost of a shift before clipping. -/
theorem shift {a u b h : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hb : 0 < b)
    (hh : 0 ≤ h) :
    (a*u+b+h)*u*(1/(a*u+b)-1/(a*u+b+h))^2 ≤ 4*h^2/(27*a*b^2) := by
  have hp : 0 < a*u+b := by positivity
  have hq : 0 < a*u+b+h := by positivity
  have hx := mul_nonneg (sq_nonneg (2*a*u-b)) (show 0 ≤ a*u+4*b by positivity)
  have hy : 27*a*u*b^2 ≤ 4*(a*u+b)^2*(a*u+b+h) := by
    linarith only [hx, mul_nonneg (sq_nonneg (a*u+b)) hh]
  rw [show 1/(a*u+b)-1/(a*u+b+h)=h/((a*u+b)*(a*u+b+h)) by field_simp; ring]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg h)]

theorem clip {x y t : ℝ} (h : x ≤ y) :
    (min t y - min t x)^2 ≤ (y-x)^2 := by
  rcases le_total t x with a | a
  · rw [min_eq_left a, min_eq_left (a.trans h)]
    simpa using sq_nonneg (y-x)
  rw [min_eq_right a]
  rcases le_total y t with b | b
  · rw [min_eq_right b]
  rw [min_eq_left b]
  nlinarith only [mul_nonneg (sub_nonneg.mpr b)
    (show 0 ≤ y+t-2*x by linarith)]

end ResidueLoss

#print axioms ResidueLoss.ratio
#print axioms ResidueLoss.accumulate
#print axioms ResidueLoss.complement
#print axioms ResidueLoss.shift
#print axioms ResidueLoss.clip
