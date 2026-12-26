import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Averaging.Shared

variable {R : Type*} [CommRing R]

/-- No degree or derivative assumption on the target. -/
theorem determinant (a h x d l t j k r s : R)
    (h₁ : l*j*r = a*(d+l*t)*x+h) (h₂ : l*k*s = a*d*x+h)
    (cancel : ∀ y : R, l*y = 0 → y = 0) :
    (d+l*t)*k*s - d*j*r = h*t := by
  apply sub_eq_zero.mp
  apply cancel
  calc
    _ = (d+l*t)*(l*k*s) - d*(l*j*r) - l*h*t := by ring
    _ = 0 := by rw [h₁,h₂]; ring

theorem collision (d l t m l' t' m' : R) :
    t*(d+l'*t')*m' - t'*(d+l*t)*m =
    d*(t*m'-t'*m) + t*t'*(l'*m'-l*m) := by ring

theorem shifts (l j k a x h e d r s z : R)
    (h₁ : l*j*r = a*e*x+h) (h₂ : l*k*s = a*d*x+h) :
    l*j*(r+a*e*k*z) = a*e*(x+l*j*k*z)+h ∧
    l*k*(s+a*d*j*z) = a*d*(x+l*j*k*z)+h := by
  constructor <;> rw [mul_add]
  · rw [h₁]; ring
  · rw [h₂]; ring

theorem collisionCost (v w i j : Int) (h : j ≤ i) (hv : v ≤ w+j) :
    2*v+2*j ≤ 2*v+i+j ∧
    w+j+2*(v-w)+v ≤ 2*v+i+j ∧
    (2*v+i+j)-(v+i)-2*(v+j) = -v-j := by omega

theorem rowCount (n v w i j : Int) :
    let m := n-v-(w+i)-(w+j)+w
    (w-2*v)-(w+i)-(w+j)+w = -(2*v+i+j) ∧
    2*v+i+j+m = n+v-w ∧
    n-(w+i)+v+j = n+v-w-(i-j) := by dsimp; omega

theorem squareSign (j a b c : R) (h : b*b = 1) :
    (j*b)*(b*a)*(b*c) = b*(j*a*c) := by
  rw [show j*b*(b*a)*(b*c) = b*(j*a*c)*(b*b) by ring, h, mul_one]

theorem semiprimeGap (n u v z : Int)
    (hz : 2*z = n-v) (h : 2*u+5*v ≤ 3*n) : u+v ≤ 3*z := by omega

theorem strictIntegerWindow (z : Int) (hm : 46 ≤ z) (hv : 2*z ≤ 111) :
    34 < z ∧ 3*z < 166 ∧ 3*(111 : Int) > 2*166 := by omega

end ExactOddAsymptotic.Averaging.Shared
