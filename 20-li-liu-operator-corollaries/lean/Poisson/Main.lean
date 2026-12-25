import Poisson.Analytic
import Poisson.Completion
import Poisson.Results
import Poisson.Reflection
import Poisson.Half
import Poisson.Two
import Poisson.Three
import Poisson.Signs
import Poisson.Props
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson

theorem comparison :
    (50/121:ℚ)^2 > 1/6 ∧ (50/121:ℚ) < Wide.x ∧
    (4189/10000:ℚ) < Wide.x ∧ Wide.x < Hankel.x ∧
    Hankel.x < 41894634272455/10^14 ∧
    Short.x < Even.x ∧ (1/40:ℚ) > 167945/10^7 ∧
    (3/125:ℚ) > 166652/10^7 := by
  decide +kernel

#print axioms comparison
end Poisson
