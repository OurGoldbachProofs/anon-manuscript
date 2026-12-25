import Poisson.Wall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Support

/-- Cross differences between two labelled Fourier families pay both diameters. -/
theorem widths (u v l m B : ℝ) (h : u-m ≤ B) (g : v-l ≤ B) :
    (u-l)+(v-m) ≤ 2*B := by linarith

theorem twoCost (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x+y)^2/(a+b) ≤ x^2/a+y^2/b := by
  field_simp
  nlinarith only [sq_nonneg (a*y-b*x)]

theorem signedAmplitude (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : a+b ≤ wall 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^2+y^2)/wall 2+x*y ≤ x^2/a+y^2/b := by
  obtain ⟨hp,he⟩ := wallRoot 2 (by norm_num)
  calc
    _ ≤ (x+y)^2 / wall 2 := by
      field_simp
      nlinarith only [mul_nonneg (mul_nonneg hx hy)
        (show 0 ≤ 2-wall 2 by nlinarith only [hp,he])]
    _ ≤ (x+y)^2/(a+b) := by gcongr
    _ ≤ _ := twoCost a b x y ha hb

/-- A simultaneous obstruction to the two short lengths of an asymmetric
    approximate functional equation in the pointwise Poisson budget. -/
theorem afe (u v : ℝ) (h : 9/2 ≤ u+v) :
    1/8 ≤ max (u/2-1) (v/2-1) := by
  rcases le_total u v with h' | h'
  · exact le_trans (by linarith : (1:ℝ)/8 ≤ v/2-1) (le_max_right ..)
  · exact le_trans (by linarith : (1:ℝ)/8 ≤ u/2-1) (le_max_left ..)

theorem sharpBlock (K : ℕ) (z : ℝ) :
    (∑ _m : Fin K, (1:ℝ)*z) = K*z ∧
    (∑ _m : Fin K, (1:ℝ)^2) = K ∧ (∑ _m : Fin K, z^2) = K*z^2 := by
  simp

#print axioms widths
#print axioms twoCost
#print axioms signedAmplitude
#print axioms afe
#print axioms sharpBlock
end Poisson.Support
