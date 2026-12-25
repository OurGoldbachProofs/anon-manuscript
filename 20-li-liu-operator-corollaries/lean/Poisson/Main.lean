import Poisson.Schur
import Poisson.Wall
import Poisson.Kernel
import Poisson.Adaptive
import Poisson.Mixed
import Poisson.Even
import Poisson.Dual
import Poisson.Props
import Poisson.Signs
import Poisson.Bounds
import Poisson.Separate
import Poisson.Quartic
import Poisson.Support

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Poisson
theorem bracket :
    (200/479:ℚ) < 2000/4777 ∧ 2000/4777 < Mixed.x ∧
    Mixed.x < 41895/100000 ∧ 10/7 < Even.x ∧ Even.x < 1464/1000 ∧
    (200/479:ℚ)^2 > 1/6 ∧ Mixed.x-2000/4777 < 274/1000000 := by
  decide +kernel

#print axioms bracket
end Poisson
