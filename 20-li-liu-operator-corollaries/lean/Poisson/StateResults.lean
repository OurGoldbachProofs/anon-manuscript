import Poisson.StateFace1
import Poisson.StateFace2
import Poisson.StateFace3
import Poisson.StateFace4
import Poisson.StateFace5
import Poisson.StateFace6
import Poisson.UHalfStateFace1
import Poisson.UHalfStateFace2
import Poisson.UHalfStateFace3
import Poisson.UHalfStateFace4
import Poisson.UHalfStateFace5
import Poisson.UHalfStateFace6
import Poisson.UHalfStateFace7
import Poisson.UHalfStateFace8
import Poisson.UHalfStateFace9
import Poisson.UHalfStateFace10
import Poisson.UHalfStateFace11
import Poisson.UHalfStateFace12
import Poisson.UHalfStateFace13
import Poisson.UHalfStateFace14
import Poisson.UHalfStateFace15
import Poisson.TwoStateFace1
import Poisson.TwoStateFace2
import Poisson.TwoStateFace3
import Poisson.TwoStateFace4
import Poisson.TwoStateFace5
import Poisson.TwoStateFace6
import Poisson.UTwoStateFace1
import Poisson.UTwoStateFace2
import Poisson.UTwoStateFace3
import Poisson.UTwoStateFace4
import Poisson.UTwoStateFace5
import Poisson.UTwoStateFace6
import Poisson.UTwoStateFace7
import Poisson.UTwoStateFace8
import Poisson.UTwoStateFace9
import Poisson.UTwoStateFace10
import Poisson.ThirdStateFace1
import Poisson.ThirdStateFace2
import Poisson.ThirdStateFace3
import Poisson.ThirdStateFace4
import Poisson.ThirdStateFace5
import Poisson.ThirdStateFace6
import Poisson.ThirdStateFace7
import Poisson.ThirdStateFace8
import Poisson.ThirdStateFace9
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
import Poisson.StateMixtures
import Poisson.StateProducts
import Poisson.UHalfStateProducts
import Poisson.TwoStateProducts
import Poisson.UTwoStateProducts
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
    (2703369:ℕ) > 2702939 ∧
    (2612154:ℕ) > 2610356 ∧
    (12672273:ℕ) > 12672113 ∧
    (12668425:ℕ) > 12668008 ∧
    (16701414:ℕ) > 16700747 ∧
    (16700570:ℕ) > 16700502 := by decide +kernel
#print axioms proportions

end Poisson.Events.Results
