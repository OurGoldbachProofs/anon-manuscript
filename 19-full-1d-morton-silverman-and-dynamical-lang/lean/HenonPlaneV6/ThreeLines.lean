import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BoundaryTriple
theorem eulerExclusion (d e : ℤ) (hd : 2 ≤ d) (h : 3-e = d^2*(3-e)) :
    e = 3 := by
  have h₁ : d^2-1 ≠ 0 := by nlinarith
  have h₂ : (d^2-1)*(3-e) = 0 := by linear_combination -h
  have := (mul_eq_zero.mp h₂).resolve_left h₁
  omega

theorem threeCases (d e : ℤ) (hd : 2 ≤ d)
    (he : e = 3*2-3+1 ∨ e = 2-1 ∨ e = 2) : 3-e ≠ d^2*(3-e) := by
  intro eq
  have := eulerExclusion d e hd eq
  omega

theorem boundaryBudget (g r D : ℤ) (hd : 1 < D) (hg : 0 ≤ g) (hr : 1 ≤ r)
    (h : (D-1)*r ≤ (D-1)*(2-2*g)) : g = 0 ∧ r ≤ 2 := by
  have H : r ≤ 2-2*g := le_of_mul_le_mul_left h (by omega)
  omega

/-- Two principal divisors supported at two points have a nonzero relation. -/
theorem relation (a b c d : ℤ) (h : a+b = 0) (j : c+d = 0)
    (nz : a ≠ 0 ∨ c ≠ 0) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ u*a+v*c = 0 ∧ u*b+v*d = 0 := by
  refine ⟨c,-a,by omega,by ring,?_⟩
  linear_combination c*h-a*j

theorem constantImage {K : Type*} [CommMonoid K]
    (u v w x y z c : K) (a b k d : ℕ) (h : x^a*y^b = c*z^k) :
    (u*x^d)^a*(v*y^d)^b*w^k = u^a*v^b*c^d*(w*z^d)^k := by
  rw [mul_pow,mul_pow,mul_pow, pow_right_comm x, pow_right_comm y,
    pow_right_comm z]
  have hh := congrArg (fun t : K => t^d) h
  rw [mul_pow,mul_pow] at hh
  rw [show u^a * v^b * c^d * (w^k * (z^k)^d) = u^a * v^b * w^k * (c^d * (z^k)^d) by ac_rfl, ← hh]
  ac_rfl

#print axioms eulerExclusion
#print axioms threeCases
#print axioms boundaryBudget
#print axioms relation
#print axioms constantImage
end BoundaryTriple
