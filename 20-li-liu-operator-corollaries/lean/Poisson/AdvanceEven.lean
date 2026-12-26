import Poisson.EvenGram

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.EvenWeights

/-- The contracted row is below the signed budget against any active parent. -/
theorem support (a m y s t : ℝ) (hm : (1-a)/3 < m) (hy : m < y)
    (hs : s ≤ 1-y) (ht : t ≤ 1-y) :
    s + y ≤ 1 ∧ s-y+t < 1+a ∧ s-y < 1-2*m := by
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- Mirror slack puts the evaluation point on the linear extension. -/
theorem extension (p q v : ℝ) (hp : 0 < p) (hq : 0 < q) (h : 1 ≤ p*q) :
    1/p ≤ q ∧ p*((1/p)*v/q) = v/q := by
  constructor
  · apply (div_le_iff₀ hp).mpr
    rw [mul_comm]
    exact h
  · field_simp

/-- A reciprocal weight controls the mixed term even on overlapping supports. -/
theorem charge (w x y r : ℝ) (hw : w^2 = 1) (hr : 0 < r) :
    (x-w*y)^2 ≤ x^2+y^2+r*x^2+y^2/r := by
  have h : 0 ≤ (r*x+w*y)^2 := sq_nonneg _
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add, mul_div_cancel₀ _ hr.ne']
  calc
    _ = (r*(x^2+y^2+r*x^2)+y^2) - (r*x+w*y)^2 +
        (w^2-1)*(r+1)*y^2 := by ring
    _ ≤ _ := by rw [hw]; linarith

/-- In the changed variable r the cross term is a total derivative. -/
theorem inversion (p f r : ℝ) (hr : 0 < r) :
    (f-r*p)^2/r = r*p^2 + f^2/r - 2*f*p := by
  field_simp
  ring

theorem straight (v r : ℝ) (hr : 0 < r) :
    (v/r)^2*(r+3*r^2/4) = v^2/r+3*v^2/4 := by
  field_simp

/-- Reciprocal majorant for the intensity of each additional marker. -/
theorem secant (m y : ℝ) (hy : m ≤ y) (hu : y ≤ 1-m) :
    m*(1-m) ≤ y*(1-y)*(4*m*(1-m)+(1-2*y)^2) := by
  have h : m*(1-m) ≤ y*(1-y) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hu)]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (1-2*y))]

theorem reflection (b c d k u : ℝ) (hd : d ≤ 0) (hu : 0 ≤ u) (hv : u ≤ 1) :
    2*b+c*k+d*k^2 ≤
      b+c*(k*u)+d*(k*u)^2+(b+c*(k*(1-u))+d*(k*(1-u))^2) := by
  have h := mul_nonneg (mul_nonneg (neg_nonneg.mpr hd) (sq_nonneg k))
    (mul_nonneg hu (sub_nonneg.mpr hv))
  linarith only [h]

theorem complete (l m z : ℝ) (hm : 0 < m) :
    l*z-m*z^2/2 ≤ l^2/(2*m) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*m)).mpr
  nlinarith only [sq_nonneg (l-m*z)]

theorem minimal (v : ℝ) :
    293/1000 ≤ 9/25-2*v/5+3*v^2/5 := by
  nlinarith only [sq_nonneg (3*v-1)]

#print axioms support
#print axioms extension
#print axioms charge
#print axioms inversion
#print axioms straight
#print axioms secant
#print axioms reflection
#print axioms complete
#print axioms minimal
end Poisson.EvenWeights
