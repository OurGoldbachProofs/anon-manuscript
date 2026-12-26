import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MixedSieve

theorem polynomial_shell (r : ℝ) (hr : r ≤ 1/2) :
    2*r-1-r/2-min r (1/4)/8 ≤ -(9/32) := by
  rcases le_total r (1/4) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem low_height (r : ℝ) (hr : r ≤ 1/4) :
    3/2-1+3*r/8 ≤ 5/8 := by linarith

theorem high_height (r u m : ℝ) (hr : r/2+1/32 ≤ 2*u)
    (hm : m-2*u ≤ -1+r/2-1/32) :
    19/16-2*u+m/2 ≤ 21/32 := by linarith

theorem small_values (u : ℝ) (hu : 9/64 ≤ u) :
    19/16-3/8-u ≤ 43/64 := by linarith

theorem cubic_budget : (19:ℚ)/16-1/2=11/16 := by norm_num

theorem local_product (h c : ℝ) (hh : h < 1) :
    (1-h)*(c/(1-h))=c := by field_simp

theorem two_weights (w v : ℝ) : 2*w*v ≤ w^2+v^2 := by nlinarith [sq_nonneg (w-v)]

theorem fixed_proportion (p : ℝ) (hp : 0 ≤ p)
    (h : (128/100000:ℝ)^16 ≤ p^15*110^16*16577) :
    2854/10^9 < p := by
  by_contra! hq
  have hpow := pow_le_pow_left₀ hp hq 15
  norm_num at hpow h
  linarith

end MixedSieve
#print axioms MixedSieve.polynomial_shell
#print axioms MixedSieve.low_height
#print axioms MixedSieve.high_height
#print axioms MixedSieve.small_values
#print axioms MixedSieve.cubic_budget
#print axioms MixedSieve.local_product
#print axioms MixedSieve.two_weights
#print axioms MixedSieve.fixed_proportion
