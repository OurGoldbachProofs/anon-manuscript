import Poisson.Variable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Poisson.Mixed.Marked

theorem oneLarge (s y z : ℝ) (hs : 0 ≤ s) (hy : 1/2 < y) (hz : 1/2 < z) :
    1 < s + y + z := by linarith

theorem markSquare (y f d : ℝ) (hy : 0 < y) :
    ((f + y*d)^2 - f^2)/y = 2*f*d + y*d^2 := by
  apply (div_eq_iff hy.ne').mpr
  ring

theorem markEdge (y f g d e : ℝ) (hy : 0 < y) :
    ((f + y*d)*(g + y*e) - f*g)/y = d*g + (f+y*d)*e := by
  apply (div_eq_iff hy.ne').mpr
  ring

theorem commonPrice (r h k x : ℝ) (hr : 0 < r) (hk : 0 < k) :
    r^4 * k^2 * x * (h/(r^3*k)) = r*k*h*x := by
  rw [← mul_div_assoc]
  apply (div_eq_iff (show r^3*k ≠ 0 by positivity)).mpr
  ring

theorem extendSlope (v z d : ℝ) :
    (z+v*d)^2 - (z^2+2*z*(v*d)) = (v*d)^2 := by ring

theorem upperCorner (u v : ℝ) (hu : u ≤ 1) (hv : 0 < v) (h : 1 ≤ u+v) :
    0 ≤ (1-u)/v ∧ (1-u)/v ≤ 1 := by
  exact ⟨div_nonneg (by linarith) hv.le, (div_le_iff₀ hv).mpr (by linarith)⟩

theorem integrableTrace (u f : ℝ) (hu : u < 1) :
    ((1-u)*f)^2/(1-u) = (1-u)*f^2 := by
  apply (div_eq_iff (sub_pos.mpr hu).ne').mpr
  ring

theorem splitNorm (u v t a b : ℝ) (hu : 0 < u) :
    u*a^2 + v*b^2 - 2*t*a*b =
      u*(a-t*b/u)^2 + (v-t^2/u)*b^2 := by
  field_simp
  ring

theorem complete (a b c t l h : ℝ) (hc : 0 < c-t^2/a) :
    2*l*b + 2*h*b*t/a - (c-t^2/a)*b^2 ≤ (l+h*t/a)^2/(c-t^2/a) := by
  have h₁ := traceBound (c-t^2/a) ((c-t^2/a)*b^2) b (l+h*t/a) hc le_rfl
  convert h₁ using 1
  ring

#print axioms oneLarge
#print axioms markSquare
#print axioms markEdge
#print axioms commonPrice
#print axioms extendSlope
#print axioms upperCorner
#print axioms integrableTrace
#print axioms splitNorm
#print axioms complete
end Poisson.Mixed.Marked
