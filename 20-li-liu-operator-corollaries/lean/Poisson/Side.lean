import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Side

theorem pairCharge (A B q x y : ℝ) (ha : 0 < A)
    (hd : q^2 ≤ A*B) : 2*q*x*y ≤ A*x^2+B*y^2 := by
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [sq_nonneg (A*x-q*y),mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg y)]

theorem narrow (x y d : ℝ) (hd : 0 < d) :
    x*y-d*y^2 ≤ x^2/(4*d) := by
  apply (le_div_iff₀ (by linarith only [hd] : 0 < 4*d)).mpr
  nlinarith only [sq_nonneg (x-2*d*y)]

theorem remainder (e d x y : ℝ) (lo : -d ≤ e) (hi : e ≤ d) :
    -(d*(x^2+y^2)) ≤ 2*e*x*y := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg (x-y)),
    mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg (x+y))]

theorem signCost (u v w : ℝ) (hw : w^2 = 1) :
    w*(u-w*v)^2 = w*u^2+w*v^2-2*u*v := by
  linear_combination (w*v^2-2*u*v)*hw

#print axioms pairCharge
#print axioms narrow
#print axioms remainder
#print axioms signCost
end Poisson.Side
