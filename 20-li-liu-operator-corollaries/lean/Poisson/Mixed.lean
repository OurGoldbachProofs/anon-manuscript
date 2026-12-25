import Poisson.MixedProfile
import Poisson.MixedCore
import Poisson.MixedBand1
import Poisson.MixedBand2
import Poisson.MixedBand3
import Poisson.MixedBound1
import Poisson.MixedBound2
import Poisson.MixedBound3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
namespace Poisson.Mixed
open Poisson.Integrals
def cap1 := Bound1.cap Band1.lo Band1.hi Band1.lo Band1.hi
def cap2 := Bound2.cap Band2.lo Band2.hi Band1.lo Band1.hi
def cap3 := Bound3.cap Band3.lo Band3.hi Band1.lo Band1.hi
def x : ℚ := 41892833/10^8
def width : ℚ := 2*x/(1+2*x)-1/10^11
def saving := Band1.saving + Band2.saving + Band3.saving
def cap := cap1 + cap2 + cap3
def margin := width*(B-eps+saving/2)-G-eps
def demand (y : ℚ) := (G-eps)/y-2*(B-G+2*eps)
theorem enough : 0 < width ∧ width < 2*x/(1+2*x) ∧ x < 418930/10^6 ∧
    bracket saving 409713745634 ∧ bracket margin 7723160 ∧
    0 < margin := by decide +kernel
theorem ceiling :
    bracket cap1 570673004712 ∧ bracket cap2 9318618352 ∧
    bracket cap3 193686370 ∧ bracket cap 580185309435 ∧
    bracket (demand (41892/10^5)) 610865818455 ∧
    bracket (demand (41891/10^5)) 852396629680 ∧
    bracket (demand (4189/10^4)) 1093938972575 ∧
    cap < demand (41892/10^5) ∧ demand (41892/10^5) < demand (41891/10^5) ∧
    demand (41891/10^5) < demand (4189/10^4) := by
  decide +kernel
#print axioms enough
#print axioms ceiling
end Poisson.Mixed
