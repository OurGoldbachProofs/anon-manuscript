import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PeriodicDensity

theorem lift {ι : Type} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∑ i ∈ s, x i = 1) (hy : ∑ i ∈ s, y i = 1)
    (hp : ∀ i ∈ s, 0 ≤ x i * y i) :
    (s.card : ℝ) - 2 ≤ ∑ i ∈ s, (1-x i)*(1-y i) := by
  have he : (∑ i ∈ s, (1-x i)*(1-y i)) = ∑ i ∈ s, (1-x i-y i+x i*y i) := by
    apply Finset.sum_congr rfl
    intros
    ring
  rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hx, hy, Finset.sum_const, nsmul_eq_mul]
  linarith [Finset.sum_nonneg hp]

theorem lift_ratio (p : ℝ) (h : 2 < p) :
    p*(p-2)/(p-1)^2 = 1-1/(p-1)^2 := by
  have hn : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem reflection (m a b : ℝ) :
    2*m^2 - ((a^2+b^2)/2) + m*(2*a+2*b-4*m) ≤ a*b := by
  nlinarith [sq_nonneg (a+b-2*m)]

theorem square_cost (x y t : ℝ) :
    2*(x-t)*(y-t) ≤ (x-t)^2+(y-t)^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem ramp_moment (x y k m : ℝ) (h : x+k*y=m)
    (hn : 0 ≤ y) (hk : 64378441/1000000000 ≤ 19017/10000*k) :
    19017/10000*x+64378441/1000000000*y ≤ 19017/10000*m := by
  nlinarith [mul_le_mul_of_nonneg_right hk hn]

theorem reciprocal_cost (w v : ℝ) (hv : w^2 ≤ v) :
    w-3465/100000*v ≤ w-3465/100000*w^2 := by linarith

theorem clipped_expectation (c d w : ℝ) (hw : 0 ≤ w) (h : c ≤ d) :
    c*w ≤ d*w := mul_le_mul_of_nonneg_right h hw

theorem density_gap (mass bound : ℝ) (hm : 458/100000 < mass)
    (hb : bound < 44/1000000) : 103*bound < mass := by linarith

theorem refined_gap (mass bound : ℝ) (hm : 4764/1000000 < mass)
    (hb : bound < 46123/1000000000) : 10231/100*bound < mass := by linarith

end PeriodicDensity
#print axioms PeriodicDensity.lift
#print axioms PeriodicDensity.lift_ratio
#print axioms PeriodicDensity.reflection
#print axioms PeriodicDensity.square_cost
#print axioms PeriodicDensity.ramp_moment
#print axioms PeriodicDensity.reciprocal_cost
#print axioms PeriodicDensity.clipped_expectation
#print axioms PeriodicDensity.density_gap
#print axioms PeriodicDensity.refined_gap
