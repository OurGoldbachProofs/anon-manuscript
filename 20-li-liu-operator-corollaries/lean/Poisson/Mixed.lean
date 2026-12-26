import Poisson.Continuous
import Poisson.MixedMiddle
import Poisson.MixedPairs
import Poisson.MixedSmall
import Poisson.MixedWide
import Poisson.MixedUpper
import Poisson.MixedTrace
import Poisson.MixedLow
import Poisson.MixedCaph
import Poisson.MixedRatio
import Poisson.MixedCore
import Poisson.MixedBand1
import Poisson.MixedBand2
import Poisson.MixedBand3
import Poisson.MixedBand4
import Poisson.MixedBand5
import Poisson.MixedBand6
import Poisson.MixedBand7
import Poisson.MixedBound1
import Poisson.MixedBound2
import Poisson.MixedBound3
import Poisson.MixedBound4
import Poisson.MixedBound5
import Poisson.MixedBound6
import Poisson.MixedBound7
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
def cap4 := Bound4.cap Band4.lo Band4.hi Band1.lo Band1.hi
def cap5 := Bound5.cap Band5.lo Band5.hi Band1.lo Band1.hi
def cap6 := Bound6.cap Band6.lo Band6.hi Band1.lo Band1.hi
def cap7 := Bound7.cap Band7.lo Band7.hi Band1.lo Band1.hi
def x : ℚ := 418869218152/10^12
def width : ℚ := 2*x/(1+2*x)-1/10^14
def paired := Band2.saving + Band3.saving + Band4.saving + Band5.saving
def tailsGain := Band6.saving + Band7.saving
def saving := Band1.saving + Interior.saving + tailsGain + Pairs.saving + Small.saving
def commonCap := cap1 + Interior.cap + cap6 + cap7 + Small.cap
def cap := commonCap + Wide.cap
def withGain (v : ℚ) := width*(B-eps+v/2)-G-eps
def margin := withGain saving
def demand (y : ℚ) := (G-eps)/y-2*(B-G+1/10^7)
def critical := (G+eps)/(2*(B-G-2*eps)+saving)
def barrier := (G-eps)/(2*(B-G+1/10^7)+cap)
def narrowBarrier := (G-eps)/(2*(B-G+1/10^7)+commonCap+Pairs.cap)
theorem scopes : bracket narrowBarrier 418820953848019 ∧
    Pairs.cap < Wide.cap ∧ barrier < 41882/10^5 ∧ 41882/10^5 < narrowBarrier ∧
    narrowBarrier < critical := by decide +kernel
#print axioms scopes
theorem enough : 0 < width ∧ width < 2*x/(1+2*x) ∧ x < 4189/10^4 ∧
    bracket saving 4390581506146 ∧ bracket margin 122 ∧
    0 < margin := by decide +kernel
theorem ablation :
    bracket (withGain Band1.saving) (-59818655479) ∧
    bracket (withGain (Band1.saving + paired + tailsGain)) (-51542883959) ∧
    withGain Band1.saving < withGain (Band1.saving + paired + tailsGain) ∧
    withGain (Band1.saving + paired + tailsGain) < 0 ∧
    bracket (withGain (Band1.saving + Interior.saving + Band6.saving)) (-747701346) ∧
    withGain (Band1.saving + Interior.saving + Band6.saving) < 0 ∧
    bracket (withGain (Band1.saving + Interior.saving + tailsGain)) (-747671998) ∧
    bracket (withGain (Band1.saving + Interior.saving + tailsGain + Pairs.saving)) (-205492) ∧
    withGain (Band1.saving + Interior.saving + tailsGain + Pairs.saving) < 0 ∧
    x < 41887/10^5 ∧ bracket critical 418869218151959 ∧ 0 < B-G-2*eps ∧ critical < x := by decide +kernel
theorem ceiling :
    bracket cap1 5077561549438 ∧ bracket cap2 13842914932 ∧
    bracket cap3 14652140412 ∧ bracket cap4 16324608793 ∧
    bracket cap5 18934194499 ∧ bracket cap6 143933302 ∧
    bracket cap7 2041630 ∧ Continuous.cap < Interior.cap ∧ bracket cap 5522004320413 ∧
    bracket (demand (41880000/10^8)) 5980998674091 ∧
    cap < demand (41880000/10^8) ∧ bracket barrier 418819971496762 ∧
    41880000/10^8 < barrier ∧ barrier < critical := by decide +kernel
#print axioms enough
#print axioms ablation
#print axioms ceiling
end Poisson.Mixed
