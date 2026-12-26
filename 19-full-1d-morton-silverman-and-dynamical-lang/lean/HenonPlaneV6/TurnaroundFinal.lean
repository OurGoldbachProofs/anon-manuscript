import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace ParabolaJets
variable {K : Type*} [Field K]

/-- Cleared terminal obstruction. No division by the third Taylor coefficient. -/
theorem terminal (E m n c H p q r s D v u : K)
    (h : n*p = v*c-u*H-m*E*q+E^2*r)
    (k : (m^2-n)*q-2*m*E*r+E^2*s = 0) :
    let e := E*p
    let M := m*p^2
    D*(M^2*q-2*M*e*p*r+e^2*p^2*s) -
      q*((D*c*v-D*H*u)*p^3-D*M*e*q+D*e^2*p*r) = 0 := by
  dsimp only
  linear_combination D*p^4*k + D*q*p^3*h

theorem jetsToNumerators (E m q v l b a j p : K)
    (f : v*(l+j*(b-a)) = -E*p) (g : v*j = m*p-E*q) :
    -v*l-v*j*(b-a) = E*p ∧ v*j*p+(-v*l-v*j*(b-a))*q = m*p^2 := by
  constructor
  · linear_combination -f
  · linear_combination p*g - q*f

/-- The two columns at a common root cancel even when leading terms drop. -/
theorem bezoutColumn (x a b c d e u v w y z : K)
    (hf : a+b*x+c*x^2+d*x^3+e*x^4 = 0)
    (hg : u+v*x+w*x^2+y*x^3+z*x^4 = 0) :
    (b*u-a*v)+(c*u-a*w)*x+(d*u-a*y)*x^2+(e*u-a*z)*x^3 = 0 ∧
    (c*u-a*w)+(d*u-a*y+c*v-b*w)*x+(e*u-a*z+d*v-b*y)*x^2+(e*v-b*z)*x^3 = 0 ∧
    (d*u-a*y)+(e*u-a*z+d*v-b*y)*x+(e*v-b*z+d*w-c*y)*x^2+(e*w-c*z)*x^3 = 0 ∧
    (e*u-a*z)+(e*v-b*z)*x+(e*w-c*z)*x^2+(e*y-d*z)*x^3 = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (b+c*x+d*x^2+e*x^3)*hg - (v+w*x+y*x^2+z*x^3)*hf
  · linear_combination (c+d*x+e*x^2)*hg - (w+y*x+z*x^2)*hf
  · linear_combination (d+e*x)*hg - (y+z*x)*hf
  · linear_combination e*hg-z*hf

theorem returnObstruction {R : Type*} [CommRing R] (φ : R →+* K)
    (x y a : R) (h : IsUnit (x-a*y)) : φ x ≠ φ a * φ y := by
  intro eq
  apply (h.map φ).ne_zero
  rw [map_sub, map_mul, eq, sub_self]

#print axioms terminal
#print axioms jetsToNumerators
#print axioms bezoutColumn
#print axioms returnObstruction
end ParabolaJets
