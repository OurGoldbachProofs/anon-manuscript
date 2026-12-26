import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace SexticCriticalCycle

/-- A full eighth denominator in a fourfold disc. -/
theorem firstEighth {j b : ℕ} (hj : j < 8) (ho : j % 2 = 1)
    (hb : 4*b < j) (ht : (j+2*b) % 3 = 0) :
    (j = 3 ∧ b = 0) ∨ (j = 7 ∧ b = 1) := by
  omega

/-- The ramification budget after excluding the twofold second centre. -/
theorem forcedPortrait {a b c d e : ℕ}
    (ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 4 ≤ c) (hd : 4 ≤ d) (he : 2 ≤ e)
    (h : a-1 + (b-1) + (c-1) + (d-1) + (e-1) ≤ 10) :
    a = 2 ∧ b = 3 ∧ c = 4 ∧ d = 4 ∧ e = 2 := by
  omega

/-- In the ring of the quartic with pole orders (3,4), normal monomials
have distinct orders, and the order required by the square is missing. -/
theorem quarticOrders {i j k l : ℕ} (hi : i < 4) (hk : k < 4)
    (h : 3*i + 4*j = 3*k + 4*l) : i = k ∧ j = l := by
  omega

theorem noSquareRemainder (i j : ℕ) : 12 + (3*i + 4*j) ≠ 17 := by
  omega

/-- The coefficients in degrees 22, 21 and 19 of the sixth/eighth
power comparison force the depressed cubic to have no linear term. -/
theorem cubicRigidity {K : Type*} [Field K] [CharZero K] {b v u w : K}
    (hv : v ≠ 0) (h₁ : 6*b = 8*u) (h₂ : 6*v = 8*w)
    (h₃ : 30*b*v = 56*u*w) : b = 0 ∧ u = 0 := by
  have hh : b*v = 0 := by
    linear_combination (7/2*v)*h₁ + (14/3*u)*h₂ - (2/3)*h₃
  have hb := (mul_eq_zero.mp hh).resolve_right hv
  refine ⟨hb, ?_⟩
  linear_combination (3/4)*hb - (1/8)*h₁

/-- The threefold rotation obstructs the nonzero quintic term. -/
theorem mixedTerm {K : Type*} [Field K] {ω c : K} (hω : ω^3 = 1)
    (hne : ω ≠ 1) (hc : c ≠ 0) : c * (ω^2)^3 * ω^2 ≠ c := by
  have h : ω^2 ≠ 1 := by
    intro h2
    apply hne
    calc
      ω = ω^2*ω := by rw [h2, one_mul]
      _ = 1 := by rw [← pow_succ, hω]
  rw [← pow_mul, show 2*3 = 3*2 by decide, pow_mul, hω, one_pow, mul_one]
  intro he
  exact h (mul_left_cancel₀ hc (he.trans (mul_one c).symm))

/-- Normalizing a zero sum on the unit circle and its conjugate gives
these two equations. The ratio would have both order three and order 28. -/
theorem directionTriple {K : Type*} [Field K] [CharZero K] {u v : K}
    (hs : u+v+1 = 0) (hc : u*v+u+v = 0) (hp : u^28 = 1) : False := by
  have hq : u^2+u+1 = 0 := by
    linear_combination (u+1)*hs - hc
  have h3 : u^3 = 1 := by
    linear_combination (u-1)*hq
  have hu : u = 1 := by
    calc
      u = (u^3)^9*u := by rw [h3, one_pow, one_mul]
      _ = u^28 := by rw [← pow_mul, ← pow_succ]
      _ = 1 := hp
  rw [hu] at hq
  norm_num at hq

/-- On the two exceptional parabolas the degree six restriction
has a nonconstant remainder after subtracting the forced square. -/
theorem collisionSquare (z : ℚ) :
    4/729*(9*z^2-12*z-4)*(9*z^2-3*z-10)*(9*z^2+6*z-7) -
      4*(z^3-z^2/2-13*z/8+121/432)^2 =
      (15660*z^2-5220*z-86321)/46656 := by
  ring

#print axioms directionTriple
#print axioms collisionSquare
#print axioms firstEighth
#print axioms forcedPortrait
#print axioms quarticOrders
#print axioms noSquareRemainder
#print axioms cubicRigidity
#print axioms mixedTerm
end SexticCriticalCycle
