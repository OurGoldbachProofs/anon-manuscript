import PoissonMaster.MultiJump.MixedUpper
import PoissonMaster.MultiJump.MixedTrace
import PoissonMaster.MultiJump.MixedLow
import PoissonMaster.MultiJump.MixedCaph
import PoissonMaster.MultiJump.MixedRatio
import PoissonMaster.MultiJump.MixedCore
import PoissonMaster.MultiJump.MixedBand1
import PoissonMaster.MultiJump.MixedBand2
import PoissonMaster.MultiJump.MixedBand3
import PoissonMaster.MultiJump.MixedBound1
import PoissonMaster.MultiJump.MixedBound2
import PoissonMaster.MultiJump.MixedBound3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Mixed
open PoissonMaster.MultiJump.Integrals
def cap1 := Bound1.cap Band1.lo Band1.hi Band1.lo Band1.hi
def cap2 := Bound2.cap Band2.lo Band2.hi Band1.lo Band1.hi
def cap3 := Bound3.cap Band3.lo Band3.hi Band1.lo Band1.hi
def x : ℚ := 418888771606/10^12
def width : ℚ := 2*x/(1+2*x)-1/10^14
def saving := Band1.saving + Band2.saving + Band3.saving
def cap := cap1 + cap2 + cap3
def withGain (v : ℚ) := width*(B-eps+v/2)-G-eps
def margin := withGain saving
def demand (y : ℚ) := (G-eps)/y-2*(B-G+1/10^7)
def critical := (G+eps)/(2*(B-G-2*eps)+saving)
def barrier := (G-eps)/(2*(B-G+1/10^7)+cap)
theorem enough : 0 < width ∧ width < 2*x/(1+2*x) ∧ x < 4189/10^4 ∧
    bracket saving 3044758874926 ∧ bracket margin 3527 ∧
    0 < margin := by decide +kernel
theorem ablation :
    bracket (withGain Band1.saving) (-10668328194) ∧
    bracket (withGain (Band1.saving + Band2.saving)) (-32999267) ∧
    withGain Band1.saving < withGain (Band1.saving + Band2.saving) ∧
    withGain (Band1.saving + Band2.saving) < 0 ∧
    bracket critical 418888771605324 ∧ 0 < B-G-2*eps ∧ critical < x := by decide +kernel
theorem ceiling :
    bracket cap1 3926538819900 ∧ bracket cap2 79805351421 ∧
    bracket cap3 962071433 ∧ bracket cap 4007306242755 ∧
    bracket (demand (41884782/10^8)) 4007388233230 ∧
    cap < demand (41884782/10^8) ∧ bracket barrier 418847823486924 ∧
    41884782/10^8 < barrier ∧ barrier < critical := by decide +kernel
end PoissonMaster.MultiJump.Mixed
