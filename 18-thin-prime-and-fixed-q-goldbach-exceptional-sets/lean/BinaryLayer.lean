import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BinaryLayer

/-- Each scale may choose its own power of the same characteristic function. -/
theorem scale_cover (r : ℚ) (ha : 1/5 ≤ r) (hb : r ≤ 1/3) :
    let gap := (1:ℚ)/100000
    (16031743/10^8 + gap ≤ r ∧ r+gap ≤ 27742396/10^8) ∨
    (25650788/10^8 + gap ≤ r ∧ r+gap ≤ 32358045/10^8) ∨
    (31261898/10^8 + gap ≤ r ∧ r+gap ≤ 33262358/10^8) ∨
    (32384120/10^8 + gap ≤ r ∧ r+gap ≤ 33318141/10^8) ∨
    (33297929/10^8 + gap ≤ r ∧ r+gap ≤ 33335501/10^8) := by
  dsimp
  rcases le_total r (27/100) with h|h
  · left; constructor <;> linarith
  right
  rcases le_total r (32/100) with k|k
  · left; constructor <;> linarith
  right
  rcases le_total r (33/100) with l|l
  · left; constructor <;> linarith
  right
  rcases le_total r (333/1000) with m|m
  · left; constructor <;> linarith
  right; constructor <;> linarith

theorem optimal_lambda (t a : ℝ) (ht : 0 < t) (ha : 0 < a) :
    1 + Real.log (a/t) - a/t ≤ 0 := by
  linarith [Real.log_le_sub_one_of_pos (div_pos ha ht)]

theorem asymmetric_sieve (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    x*y ≤ (x^2/a*b+y^2/b*a)/2 := by
  field_simp
  nlinarith only [sq_nonneg (x*b-y*a)]

theorem reflected_pair (x y m A : ℝ)
    (h : (x-m)^2 + (y-m)^2 ≤ 2*A)
    (hz : m*(x+y-2*m) = 0) :
    m^2-A ≤ x*y := by
  nlinarith [sq_nonneg (x+y-2*m)]

theorem signed_residual (f g t : ℝ) (ht : 0 ≤ t) :
    2*(f*g*t) ≤ (f^2+g^2)*t := by
  nlinarith only [mul_nonneg (sq_nonneg (f-g)) ht]

theorem certified_budget (A B m ka kb : ℚ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hm : A+3387/100000*B=m)
    (hl : 9512/10000 ≤ m) (hka : ka ≤ 1901645081/10^9)
    (hkb : kb ≤ 64378441/10^9) :
    64/100000 < 2*m^2-ka*A-kb*B-2024/10^8 := by
  nlinarith only [mul_le_mul_of_nonneg_right hka ha, mul_le_mul_of_nonneg_right hkb hb,
    ha, hb, hm, hl, sq_nonneg (m-9512/10000)]

theorem tuples (x : ℚ) (hx : 64/100000 < x) :
    1/10^6 < 2*x*(3465/100000)^2-5367968/10^13 := by linarith

end BinaryLayer
#print axioms BinaryLayer.scale_cover
#print axioms BinaryLayer.optimal_lambda
#print axioms BinaryLayer.asymmetric_sieve
#print axioms BinaryLayer.reflected_pair
#print axioms BinaryLayer.signed_residual
#print axioms BinaryLayer.certified_budget
#print axioms BinaryLayer.tuples
