import Poisson.Continuous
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
import Poisson.MixedBound1
import Poisson.MixedBound2
import Poisson.MixedBound3
import Poisson.MixedBound4
import Poisson.MixedBound5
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
def x : ℚ := 418879683287/10^12
def width : ℚ := 2*x/(1+2*x)-1/10^14
def saving := Band1.saving + Band2.saving + Band3.saving + Band4.saving + Band5.saving
def cap := cap1 + Continuous.cap + cap4 + cap5
def withGain (v : ℚ) := width*(B-eps+v/2)-G-eps
def margin := withGain saving
def demand (y : ℚ) := (G-eps)/y-2*(B-G+1/10^7)
def critical := (G+eps)/(2*(B-G-2*eps)+saving)
def barrier := (G-eps)/(2*(B-G+1/10^7)+cap)
theorem enough : 0 < width ∧ width < 2*x/(1+2*x) ∧ x < 4189/10^4 ∧
    bracket saving 3848344237107 ∧ bracket margin 3027 ∧
    0 < margin := by decide +kernel
theorem ablation :
    bracket (withGain Band1.saving) (-12975651149) ∧
    bracket (withGain (Band1.saving + Band2.saving + Band3.saving)) (-12064604) ∧
    withGain Band1.saving < withGain (Band1.saving + Band2.saving + Band3.saving) ∧
    withGain (Band1.saving + Band2.saving + Band3.saving) < 0 ∧
    bracket (withGain (Band1.saving + Band2.saving + Band3.saving + Band4.saving)) (-71464) ∧
    withGain (Band1.saving + Band2.saving + Band3.saving + Band4.saving) < 0 ∧
    bracket critical 418879683286404 ∧ 0 < B-G-2*eps ∧ critical < x := by decide +kernel
theorem ceiling :
    bracket cap1 5009237498783 ∧ bracket cap2 48099368861 ∧
    bracket cap3 53028959526 ∧ bracket cap4 368210568 ∧
    bracket cap5 4544671 ∧ bracket cap 5110806620204 ∧
    bracket (demand (41880000/10^8)) 5677772680189 ∧
    cap < demand (41880000/10^8) ∧ bracket barrier 418824689049724 ∧
    41880000/10^8 < barrier ∧ barrier < critical := by decide +kernel
#print axioms enough
#print axioms ablation
#print axioms ceiling
end Poisson.Mixed
