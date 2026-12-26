import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CofactorSteps

theorem abel {α : Type*} [Fintype α] (x y b : α → ℝ)
    (h : ∀ i, x i + y i ≥ 0) (hb : ∀ i, 0 ≤ b i) :
    -(∑ i, b i*x i) ≤ ∑ i, b i*y i := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [h i]) (hb i)

theorem forcedCost (s p q d : ℝ)
    (hq : 0 ≤ q)
    (hd : (s+1)/2 - (s-3)*p/2 ≤ d)
    (he : 2*p+1-q = d) :
    s-1 ≤ (s+1)*p := by
  linarith

theorem foldCoefficient (s j a b : ℝ) (hj : 0 < j) (hk : j < s+1)
    (ha : (s+1-j)*a = j*b) :
    (s+1-2*j)/j*a = -((s+1-2*(s+1-j))/(s+1-j)*b) := by
  have h : 0 < s+1-j := by linarith
  field_simp
  linear_combination (s+1-2*j)*ha

theorem abelStep (s j : ℝ) (hs : 0 < s) (hj : 0 < j) :
    (s+1-2*(j+1))/(j+1) < (s+1-2*j)/j := by
  rw [div_lt_div_iff₀ (by linarith : 0 < j+1) hj]
  linarith

theorem cubicNumerator (k h : ℝ) :
    (h*(h+1)-6)*(k-1)-(4*h-8)*k*(k-1)/2 + k*(k-1)*(k-2) =
    (k-1)*((h-k)^2+h+2*k-6) := by ring

theorem pairedGain (d B t a z : ℝ) (hd : 0 < d) (hb : 0 < B)
    (hl : 1-4*t*(B+1)/(B*d^2) ≤ a) (hz : 2*t ≤ z) :
    1-4*t/(d^2)-4*t/(B*d^2)+2*t ≤ a+z := by
  have eq : 4*t*(B+1)/(B*d^2) = 4*t/(d^2)+4*t/(B*d^2) := by
    field_simp
  rw [eq] at hl
  linarith

end CofactorSteps

#print axioms CofactorSteps.abel
#print axioms CofactorSteps.forcedCost
#print axioms CofactorSteps.foldCoefficient
#print axioms CofactorSteps.abelStep
#print axioms CofactorSteps.cubicNumerator
#print axioms CofactorSteps.pairedGain
