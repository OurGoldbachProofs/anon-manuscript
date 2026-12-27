import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

variable {K : Type*} [Field K]

/-- Homogeneous identities keep the denominators visible. -/
theorem dihedralPullback (A B C r u : K) (h : A = B + C)
    (hb : C * r ^ 2 = -B) (hu : u ^ 3 * (1-r) = 1+r) :
    A * (u ^ 3 + 1) ^ 2 = 4 * C * u ^ 3 ∧
    (u ^ 3 - 1) * (1-r) = 2*r ∧ (u ^ 3 + 1) * (1-r) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (u^3+1)^2 * h + (u^3+1)^2 * hb +
      C * (u^3-1 + r*(u^3+1)) * hu
  · linear_combination hu
  · linear_combination hu

theorem quarticPullback (A B C i t u : K) (h : A = B + C)
    (hi : i ^ 2 = -1) (ht : C * t ^ 4 = -B) (hu : u ^ 3 * (1-t) = i*(1+t)) :
    C*(1-t^4) = A ∧ (u^3+i)*(1-t) = 2*i ∧
    (u^3+1)*(1-t) = (i-1)*(t-i) ∧ (u^3-1)*(1-t) = (i+1)*(t+i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -h - ht
  · linear_combination hu
  · linear_combination hu + hi
  · linear_combination hu - hi

theorem quarticBranchDivisor (i u : K) (hi : i^2 = -1) :
    (u^3+i)^4 - (u^3-i)^4 = 8*i*u^3*(u^3-1)*(u^3+1) := by
  linear_combination 8*i*u^3 * hi

theorem flagDeterminant (z u v : K) :
    (1-u)*(z-z^2*v) - (1-v)*(z-z^2*u) = (z-z^2)*(v-u) := by
  ring

theorem rootDistances (z u : K) (hz : z^2+z+1=0) :
    (u-1)*(u-z)*(u-z^2) = u^3-1 ∧ (z-z^2)^2 = -3 := by
  constructor
  · linear_combination (u-1)*(z-1-u) * hz
  · linear_combination (z^2-3*z+3) * hz

theorem rescaledCubic (x rho : K) (h : rho^2 = -3) :
    (1+rho*x)^3-1 = rho^3*(x^3-rho*x^2-x) := by
  linear_combination (rho*x+rho^2*x^2) * h

theorem binaryLifts (z : K) :
    (1+2*z)^2-1 = 4*(z+z^2) ∧
    (1+2*z)^4-1 = 8*(z+3*z^2+4*z^3+2*z^4) := by
  constructor <;> ring

theorem binaryQuarticFlags [CharZero K] (i z e u : K) (hi : i^2 = -1) (he : e^2 = 1)
    (hu : u^3*(1-e*i*(1+2*z)) = i*(1+e*i*(1+2*z))) :
    (u^3+e)*(1+2*z*(1+z)) = -2*z*(i*(1+z)-e*z) := by
  have aux : (e*i)^2 = -1 := by rw [mul_pow, he, hi, one_mul]
  have a : u^3*(1+2*z*(1+z))*2 = i*(2*e*i*(1+2*z)-4*z*(1+z)) := by
    linear_combination (1+e*i*(1+2*z))*hu + (u^3+i)*(1+2*z)^2 * aux
  have b : i*(e*i) = -e := by rw [← mul_assoc, mul_comm i e, mul_assoc, ← sq, hi, mul_neg_one]
  linear_combination a / 2 + (1+2*z)*b

#print axioms dihedralPullback
#print axioms quarticPullback
#print axioms quarticBranchDivisor
#print axioms flagDeterminant
#print axioms rootDistances
#print axioms rescaledCubic
#print axioms binaryLifts
#print axioms binaryQuarticFlags

end GeneralizedFermatOrderThree
