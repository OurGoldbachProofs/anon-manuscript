import Char2Symplectic.CycleSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
open Polynomial

/-- Compare two directed coefficient equations, allowing either (or both)
of the graph scalars to vanish. -/
theorem derivativePair {R : Type*} [CommRing R] [IsDomain R]
    (hi hj si sj x y z : R) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : hj*(x*y) + si*z = 0) (k : hi*(x*y) + sj*z = 0) :
    hi*si = hj*sj ∧ (si = 0 → hj = 0) ∧ (sj = 0 → hi = 0) := by
  have hxy := mul_ne_zero hx hy
  refine ⟨?_,?_,?_⟩
  · apply mul_right_cancel₀ hxy
    linear_combination si * k - sj * h
  · intro e
    rw [e,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hxy
  · intro e
    rw [e,zero_mul,add_zero] at k
    exact (mul_eq_zero.mp k).resolve_right hxy

/-- The two possible positions of a linear factor. All input equalities
are coefficient identities for a product of two linear polynomials. -/
theorem linearPlacement {R : Type*} [CommRing R] [IsDomain R]
    (a b c d p h u v : R)
    (h₀ : a*c = p*u) (h₁ : a*d+b*c = p*v+h*u) (h₂ : b*d = h*v) :
    h*a = p*b ∨ h*c = p*d := by
  have eq : (h*a - p*b)*(h*c - p*d) = 0 := by
    linear_combination h^2 * h₀ - h*p * h₁ + p^2 * h₂
  exact (mul_eq_zero.mp eq).imp sub_eq_zero.mp sub_eq_zero.mp

variable {K : Type*} [Field K]

/-- In the octic situation the remainder is a scalar, since the dividend
and divisor are quadratic and linear in the same invariant. -/
theorem scalarRemainder (a b p h q : K[X]) (r : K) (ha : a ≠ 0)
    (deg : a.natDegree < p.natDegree) (he : p = h*q + C r) (rel : h*a = p*b) :
    r = 0 := by
  by_contra hr
  have eq : C r * a = p*(a-q*b) := by
    linear_combination -a * he - q * rel
  have nz : C r * a ≠ 0 := mul_ne_zero (C_ne_zero.mpr hr) ha
  rw [eq] at nz
  have hh := congrArg natDegree eq
  rw [natDegree_mul (C_ne_zero.mpr hr) ha,natDegree_C,zero_add,
      natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at hh
  omega

theorem crossRemainder (a b c d p h q u v : K[X]) (r : K)
    (ha : a ≠ 0) (hc : c ≠ 0) (da : a.natDegree < p.natDegree)
    (dc : c.natDegree < p.natDegree) (he : p = h*q + C r)
    (h₀ : a*c = p*u) (h₁ : a*d+b*c = p*v+h*u) (h₂ : b*d = h*v) :
    r = 0 := by
  rcases linearPlacement a b c d p h u v h₀ h₁ h₂ with k|k
  · exact scalarRemainder a b p h q r ha da he k
  · exact scalarRemainder c d p h q r hc dc he k

end Char2Symplectic.Network
