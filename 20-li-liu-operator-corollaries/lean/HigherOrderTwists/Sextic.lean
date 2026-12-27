import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace Sextic
variable {R : Type} [CommRing R]

theorem scale (x y a u : R) (h : y^2=x^3+a) :
    (u^3*y)^2 = (u^2*x)^3+u^6*a := by rw [mul_pow,h]; ring

theorem rotation (x y a z : R) (hz : z^3=1) (h : y^2=x^3+a) :
    y^2 = (z*x)^3+a := by rw [mul_pow,hz,one_mul,h]

theorem eisenstein (z : R) (hz : z^2+z+1=0) :
    z^3=1 ∧ (1+2*z)^2 = -3 ∧ (1+2*z)^6 = -27 := by
  have h : (1+2*z)^2 = -3 := by
    calc
      _ = 4*(z^2+z+1)-3 := by ring
      _ = _ := by rw [hz]; ring
  refine ⟨?_,h,?_⟩
  · calc
      _ = (z-1)*(z^2+z+1)+1 := by ring
      _ = _ := by rw [hz]; ring
  · rw [show (6:ℕ)=2*3 by rfl,pow_mul,h]; ring

theorem kummer (x y a s : R) (h : y^2=x^3+a) (hs : s^2=a) :
    (y-s)*(y+s)=x^3 := by
  calc
    _ = y^2-s^2 := by ring
    _ = _ := by rw [h,hs]; ring

theorem cubic_norm (x y a t : R) (h : y^2=x^3+a) (ht : t^3 = -a) :
    (x-t)*(x^2+x*t+t^2)=y^2 := by
  calc
    _ = x^3-t^3 := by ring
    _ = _ := by rw [ht,h]; ring

theorem isogeny (x y a : R) (h : y^2=x^3+a) :
    (y*(x^3-8*a))^2 = (x^3+4*a)^3 - 27*a*(x^3)^2 := by rw [mul_pow,h]; ring

theorem fiber (x a t : R) (h : x^3+4*a=t*x^2) :
    x^3-t*x^2+4*a=0 := by rw [← h]; ring

theorem dual (a : R) : -27*(-27*a)=3^6*a := by ring

theorem quadratic_twist (D t x y : R) (h : t*y^2=x^3+D) :
    (t^2*y)^2 = (t*x)^3 + D*t^3 := by
  calc
    _ = t^3*(t*y^2) := by ring
    _ = _ := by rw [h]; ring

theorem composite (p : R) : p^3*p^2=p^5 ∧ p^3*p^4=p^6*p := by constructor <;> ring

end Sextic

end HigherOrderTwists
