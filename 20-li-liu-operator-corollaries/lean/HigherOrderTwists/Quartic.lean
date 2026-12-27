import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace Quartic
variable {R : Type} [CommRing R]

theorem scale (x y a u : R) (h : y^2=x^3+a*x) :
    (u^3*y)^2 = (u^2*x)^3+(u^4*a)*(u^2*x) := by rw [mul_pow,h]; ring

theorem rotation (x y a i : R) (hi : i^2 = -1) (h : y^2=x^3+a*x) :
    (i*y)^2 = (-x)^3+a*(-x) := by rw [mul_pow,hi,h]; ring

theorem gaussian (i : R) (hi : i^2 = -1) :
    (1+i)^2 = 2*i ∧ (1+i)^4 = -4 := by
  have e : (1+i)^2 = 2*i := by rw [add_sq,hi]; ring
  exact ⟨e,by rw [show (4:ℕ)=2*2 by rfl,pow_mul,e,mul_pow,hi]; ring⟩

/-- Cleared coordinates X = (x²+a)/x, Y = y(x²-a)/x². -/
theorem isogeny (x y a : R) (h : y^2=x^3+a*x) :
    (y*(x^2-a))^2 = x*(x^2+a)^3 - 4*a*x^3*(x^2+a) := by rw [mul_pow,h]; ring

theorem fiber (x a t : R) (h : x^2+a=t*x) : x^2-t*x+a=0 := by
  rw [← h]; ring

theorem dual_x (x a : R) : (x^2+a)^2-4*a*x^2=(x^2-a)^2 := by ring

theorem kummer (x y a d u v : R) (hx : x*v^2=d*u^2) (h : y^2=x^3+a*x) :
    (y*v^3)^2 = d*u^2*(d^2*u^4+a*v^4) := by
  calc
    _ = (x*v^2)^3+a*(x*v^2)*v^4 := by rw [mul_pow,h]; ring
    _ = _ := by rw [hx]; ring

theorem quadratic_twist (D t x y : R) (h : t*y^2=x^3+D*x) :
    (t^2*y)^2 = (t*x)^3 + D*t^2*(t*x) := by
  calc
    _ = t^3*(t*y^2) := by ring
    _ = _ := by rw [h]; ring

theorem inverse_exponent (p : R) : p*p^3=p^4 := by ring

end Quartic

end HigherOrderTwists
