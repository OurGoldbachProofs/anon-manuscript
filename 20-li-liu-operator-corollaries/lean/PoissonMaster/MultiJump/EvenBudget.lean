import PoissonMaster.MultiJump.EvenLarge
import PoissonMaster.MultiJump.EvenMoments
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Even
open PoissonMaster.MultiJump.EvenKernel
open PoissonMaster.MultiJump.Integrals
def x : ℚ := 1457046943/1000000000
def width := 2*x/(1+2*x)-1/10^10
def saving := gain1+gain2
def costCap := cap1+cap2
def gV : ℚ := 0
def bV : ℚ := 0
def centreLink : ℚ := 0
def value (v : ℚ) : ℚ :=
  width*(B-(allFee-saving)/2+v*(removed/2+cut^2*bV+cut*centreLink))-(G+v*cut*gV)-err
def margin := min (value (val rootFloor)) (value (val (rootFloor+1)))
theorem supports : 0 < cut ∧ cut < 1/2 ∧ 2*cut < h ∧
    0 < width ∧ width < 2*x/(1+2*x) ∧ h*width < 2*(2*x-1)/(1+2*x) ∧
    x = 1457046943/10^9 ∧ x < 1457052/10^6 ∧
    (583444 : ℚ) ≤ margin*10^16 ∧ margin*10^16 < 583445 ∧ 0 < margin := by decide +kernel
theorem packetEffect :
    d = d2 ∧ d < 0 ∧
    0 < gain1 ∧ gain1 < gain2 ∧
    margin-width*saving/2+2*err < 0 := by decide +kernel
end PoissonMaster.MultiJump.Even
