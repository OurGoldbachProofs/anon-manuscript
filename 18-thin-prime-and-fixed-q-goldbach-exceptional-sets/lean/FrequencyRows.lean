import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FrequencyRows

/-- Eliminate the middle frequency before comparing projected slopes. -/
theorem path {x y z a b c d m n e f : ℝ} (h : a*x-b*y=m+e) (k : c*y-d*z=n+f) :
    a*c*x-b*d*z = c*m+b*n+(c*e+b*f) := by
  linarith only [congrArg (fun t => c*t) h, congrArg (fun t => b*t) k]

theorem eliminate {x z a b c d m n e f : ℝ}
    (h : a*x-b*z=m+e) (k : c*x-d*z=n+f) :
    (a*d-b*c)*x = d*m-b*n+(d*e-b*f) := by
  linarith only [congrArg (fun t => d*t) h, congrArg (fun t => b*t) k]

/-- The number of multiples and the width use the same divisor. -/
theorem ray {M q k W Z P T : ℝ} (hM : 0 < M) (hk : 0 < k)
    (hW : 0 < W) (hT : 0 < T) 
    (hc : M*k*Z ≤ W) (hl : W*P ≤ T*Z) (he : q ≤ P*k) :
    M*q ≤ T := by
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ M*k by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hc hT.le
  have h₃ := mul_le_mul_of_nonneg_left he (show 0 ≤ W*M by positivity)
  apply le_of_mul_le_mul_left _ hW
  linarith only [h₁, h₂, h₃]

/-- A rational perturbation with common denominator disappears on progression shifts. -/
theorem progression (n a b d k : ℤ) :
    (a+d*k)^2-(b+d*n)^2-(a^2-b^2) =
      d*(2*a*k+d*k^2-2*b*n-d*n^2) := by ring

theorem count_balance {x D L f C : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) 
    (ha : x ≤ D*f) (hb : f*x ≤ D*L*C) :
    x^2 ≤ D^2*L*C := by
  linarith only [mul_le_mul_of_nonneg_right ha hx,
    mul_le_mul_of_nonneg_left hb hD]

end FrequencyRows

#print axioms FrequencyRows.path
#print axioms FrequencyRows.eliminate
#print axioms FrequencyRows.ray
#print axioms FrequencyRows.progression
#print axioms FrequencyRows.count_balance
