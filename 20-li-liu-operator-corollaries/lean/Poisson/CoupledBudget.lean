import Poisson.CoupledMoments
import Poisson.CoupledLarge
import Poisson.CoupledNorm
import Poisson.CoupledLink
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace Poisson.Coupled
open Poisson.EvenKernel
open Poisson.EvenGram
def x : ℚ := 6754713919/5000000000
def width := 2*x/(1+2*x)-1/10^11
def saving := Middle.gain+Large.gain+Pair.gain
def costCap := Middle.cap+Large.cap+Pair.cap
def gV : ℚ := CoupledSide.G
def bV : ℚ := CoupledSide.B
def centreLink : ℚ := CoupledCross.S
def value (v : ℚ) : ℚ :=
  width*(B-(allFee-saving)/2+v*(removed/2+cut^2*bV+cut*centreLink))-(G+v*cut*gV)-err
def margin := min (value (realBox rootFloor)) (value (realBox (rootFloor+1)))
theorem supports : 0 < cut ∧ cut < 1/2 ∧ 2*cut < h ∧
    0 < width ∧ width < 2*x/(1+2*x) ∧ h*width < 2*(2*x-1)/(1+2*x) ∧
    x = 13509427838/10^10 ∧ x < 1350943026/10^9 ∧
    (22302555 : ℚ) ≤ margin*10^16 ∧ margin*10^16 < 22302556 ∧ 0 < margin := by decide +kernel
theorem packetEffect :
    d = d2 ∧ cut = CoupledCross.a ∧ CoupledSide.d = CoupledSide.d2 ∧ c = CoupledSide.c ∧
    0 < Pair.gain ∧ Pair.gain < Middle.gain ∧ Middle.gain < Large.gain ∧
    max (value (realBox rootFloor)) (value (realBox (rootFloor+1)))-width*saving/2+2*err < 0 :=
  by decide +kernel
#print axioms supports
#print axioms packetEffect
end Poisson.Coupled
