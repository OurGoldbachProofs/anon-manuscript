import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DigitProjection

theorem ramp_three (a x y z : ℝ) (ha : a < 1/3) (hs : x+y+z=1) :
    (x-a)/(1-3*a)+(y-a)/(1-3*a)+(z-a)/(1-3*a)=1 := by
  rw [← add_div, ← add_div, div_eq_iff (by linarith : 1-3*a ≠ 0)]
  linarith

theorem mixed_zero (i d r g : ℝ) (hr : r+g+d < i) :
    2*r-i-(i-g) < r-i-d := by linarith

theorem projected_pair (i d a g r : ℝ) (ha : d < a) :
    ((r-i-a-g)+(r-(i-g)-a))/2 < r-i-d := by linarith

theorem area_saving (i d g w r : ℝ) (hw : g+d < w) :
    r-w-(i-g) < r-i-d := by linarith

theorem common_line (i d g r : ℝ) (hr : g+d < r) :
    -(i-g) < r-i-d := by linarith

theorem cs_absorption (e main tail : ℝ) (he : 0 ≤ e) (hmain : 0 ≤ main)
    (h : e ≤ Real.sqrt (e*main) + tail) : e ≤ main+2*tail := by
  have hsq := Real.sq_sqrt (mul_nonneg he hmain)
  have hn : 2 * Real.sqrt (e*main) ≤ e + main := by
    nlinarith [sq_nonneg (e-main), Real.sqrt_nonneg (e*main)]
  linarith

theorem cross_sum {ι : Type} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, x i * y i)^2 ≤ (∑ i ∈ s, (x i)^2) * ∑ i ∈ s, (y i)^2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s x y

theorem volume_rank (i d x r k : ℝ) (hx : x ≤ 1-2*i+2*d)
    (hk : k ≤ 6*r-2) (hl : 3-x ≤ 2*(2-2*r)+k) : i-d ≤ r := by linarith

theorem rank_budget (i d u x : ℝ) (hu : u ≤ 2*d)
    (hx : u=x/2+i+d-1/2) : x+u ≤ 1+4*d-2*i := by linarith

theorem gap_interval (a k r l : ℝ) (ha : a+k < r) (hb : r < l-a-k) :
    r+a+k < l ∧ k < r-a := by constructor <;> linarith

theorem prefix_balance (h d j x : ℝ) (hh : 0 < h) :
    d-2*((d+j*(1-x))/(h+2)) = (h*d-2*j*(1-x))/(h+2) := by
  have hne : h+2 ≠ 0 := by linarith
  field_simp
  ring

end DigitProjection
#print axioms DigitProjection.ramp_three
#print axioms DigitProjection.mixed_zero
#print axioms DigitProjection.projected_pair
#print axioms DigitProjection.area_saving
#print axioms DigitProjection.common_line
#print axioms DigitProjection.cs_absorption
#print axioms DigitProjection.cross_sum
#print axioms DigitProjection.volume_rank
#print axioms DigitProjection.rank_budget
#print axioms DigitProjection.gap_interval
#print axioms DigitProjection.prefix_balance
