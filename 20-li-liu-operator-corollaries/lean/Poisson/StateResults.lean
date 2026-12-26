import Poisson.StateFace1
import Poisson.StateFace2
import Poisson.StateFace3
import Poisson.StateFace4
import Poisson.StateFace5
import Poisson.StateFace6
import Poisson.TwoStateFace1
import Poisson.TwoStateFace2
import Poisson.TwoStateFace3
import Poisson.TwoStateFace4
import Poisson.TwoStateFace5
import Poisson.TwoStateFace6
import Poisson.ThirdStateFace1
import Poisson.ThirdStateFace2
import Poisson.ThirdStateFace3
import Poisson.ThirdStateFace4
import Poisson.ThirdStateFace5
import Poisson.ThirdStateFace6
import Poisson.FifthStateFace1
import Poisson.FifthStateFace2
import Poisson.FifthStateFace3
import Poisson.FifthStateFace4
import Poisson.FifthStateFace5
import Poisson.FifthStateFace6
import Poisson.FifthStateFace7
import Poisson.FifthStateFace8
import Poisson.FifthStateFace9
import Poisson.StateNewRow
import Poisson.StateProducts
import Poisson.TwoStateProducts
import Poisson.ThirdStateProducts
import Poisson.FifthStateProducts
import Poisson.SoHalf
import Poisson.UspHalf
import Poisson.SoTwo
import Poisson.UspTwo
import Poisson.SoThree
import Poisson.UspThree
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
noncomputable section
namespace Poisson.Events.Results

theorem proportions :
    (2702939:ℕ) > 2700131 ∧
    (2610356:ℕ) > 2607750 ∧
    (12672113:ℕ) > 12670646 ∧
    (12668008:ℕ) > 12666587 ∧
    (16700747:ℕ) > 16699278 ∧
    (16700502:ℕ) > 16698380 := by decide +kernel
#print axioms proportions

end Poisson.Events.Results
