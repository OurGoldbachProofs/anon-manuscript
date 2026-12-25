import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Poisson.Hankel

/-- Two disjoint groups of square rows.  The mixed cubic monomials
cancel because these are products of the same random variables. -/
theorem commute (w x a b c d : ℝ) (hw : w^2 = 1) :
   (a-w*b)*x*c+(c-w*d)*w*x*b = x*(a*c-b*d) := by
  linear_combination -x*b*d*hw

theorem squareRow (a b z y w : ℝ) (hw : w^2 = 1) :
    a^2+b^2-2*w*a*b-2*z*(a-w*b)*y+z^2*y^2 = (a-w*b-z*y)^2 := by
  linear_combination -b^2*hw

theorem signSplit (a b w : ℝ) (hw : w^2 = 1) :
    (a-w*b)^2 = (1+w)/2*(a-b)^2+(1-w)/2*(a+b)^2 := by
  linear_combination b^2*hw

theorem intervalRow (u v : ℝ) (hu : 0 < u) (h : 1 < u*v) :
    u*min (1/u) v = 1 ∧ u^2*(1/u) = u := by
  rw [min_eq_left ((div_le_iff₀ hu).mpr (by linarith only [h,mul_comm v u]))]
  constructor <;> field_simp

theorem correction (L M P residual e z : ℝ)
    (h : 0 ≤ P-residual-2*z*L+z^2*M)
    (he : e ≤ 2*z*L-z^2*M) : residual ≤ P-e := by
  linarith only [h,he]

theorem dirichlet (f df g dg : ℝ) :
    (df*g+f*dg)^2 = f^2*dg^2 + df*(df*g^2+2*f*g*dg) := by ring

#print axioms commute
#print axioms squareRow
#print axioms signSplit
#print axioms intervalRow
#print axioms correction
#print axioms dirichlet

theorem reverseRow (t r d : ℝ) (ht : 0 < t) :
    (r-d/t)^2 - d^2/t^2 = r^2-2*r*d/t := by field_simp; ring
#print axioms reverseRow
end Poisson.Hankel
