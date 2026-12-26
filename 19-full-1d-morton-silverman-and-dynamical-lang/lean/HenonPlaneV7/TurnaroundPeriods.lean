import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DirectionReturns
variable {K : Type*} [Field K]

theorem transverse (D E A B C c : K)
    (h : D*c+E = 0) (g : A*c^2+B*c+C = 0) :
    A*E^2-B*E*D+C*D^2 = 0 := by
  linear_combination (A*(E-D*c)-B*D)*h + D^2*g

/-- Eliminate both coordinates of weight two without dividing by a minor. -/
theorem eliminate (f g h a b c d x y L N : K)
    (hf : f+a*L+b*N = 0) (hg : g+c*L+d*N = 0) (hh : h+x*L+y*N = 0) :
    (a*d-b*c)*h-(x*d-y*c)*f-(y*a-x*b)*g = 0 := by
  linear_combination (a*d-b*c)*hh - (x*d-y*c)*hf - (y*a-x*b)*hg

/-- The symmetric polar form cancels the entire first variation. -/
theorem polar (a b c x y u v t : K) (h : a*x^2+b*x*y+c*y^2 = 0) :
    (2*a*(x+t*u)+b*(y+t*v))*(x-t*u) +
    (b*(x+t*u)+2*c*(y+t*v))*(y-t*v) =
    -2*t^2*(a*u^2+b*u*v+c*v^2) := by
  linear_combination 2*h

theorem doubleZero (x u d e : K) (hx : x ≠ 0)
    (h : d*x = 0) (g : e*x-d*u = 0) : d = 0 ∧ e = 0 := by
  have hd := (mul_eq_zero.mp h).resolve_right hx
  rw [hd, zero_mul, sub_zero] at g
  exact ⟨hd,(mul_eq_zero.mp g).resolve_right hx⟩

theorem recover (b t c₀ c₁ : K) (ht : c₀ ≠ 0)
    (h : t = c₀) (g : b*t = c₁) : b = c₁/c₀ := by
  rw [h] at g
  exact (eq_div_iff ht).mpr g

/-- Two cosets recover the high half of a polynomial of degree below twice the grid size. -/
theorem twoCosets (a b beta : K) (h : beta ≠ 1) :
    ((a+beta*b)-(a+b))/(beta-1) = b := by
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  ring

theorem productScale (B M q c z : K) (h : B*z = c-q*M) (g : M = 0) :
    B*z = c := by simp [h,g]

theorem homogeneous (X Y s r d a b c e : K) :
    ((a*Y^2+b*(X*Y))*Y+(c*(X*Y)+e*X^2)*X)*(Y^2*Y) +
        (s*Y^2+r*(X*Y)+d*X^2)*(X^2)^2 =
    (a*Y^3+b*X*Y^2+c*X^2*Y+e*X^3)*Y^3 + X^4*(s*Y^2+r*X*Y+d*X^2) := by
  ring

theorem gridBound : 8*(2046+8125+44638+264127) + 124*19 = (2553844:ℕ) ∧
    (2553844:ℕ) < 2^22 ∧ 5*2553580+190 < (2:ℕ)^24 ∧ (2719155:ℕ) < 2^22 := by
  decide +kernel

#print axioms transverse
#print axioms eliminate
#print axioms polar
#print axioms doubleZero
#print axioms recover
#print axioms twoCosets
#print axioms productScale
#print axioms homogeneous
#print axioms gridBound
end DirectionReturns
