import PoissonMaster.SignAnalytic
import PoissonMaster.SignCompletion
import PoissonMaster.SignResults
import PoissonMaster.SignReflection
import PoissonMaster.SignHalf
import PoissonMaster.SignTwo
import PoissonMaster.SignThree
import PoissonMaster.SignSigns
import PoissonMaster.SignProps
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace PoissonMaster.SOS

theorem comparison :
    (50/121:ℚ)^2 > 1/6 ∧ (50/121:ℚ) < Wide.x ∧
    (4189/10000:ℚ) < Wide.x ∧ Wide.x < Hankel.x ∧
    Hankel.x < 41894634272455/10^14 ∧
    Short.x < Even.x ∧ (1/40:ℚ) > 167945/10^7 ∧
    (3/125:ℚ) > 166652/10^7 := by
  decide +kernel

end PoissonMaster.SOS
