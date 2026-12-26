import PoissonMaster.MultiJump.CoupledLarge
import PoissonMaster.MultiJump.CoupledMoments
import PoissonMaster.MultiJump.CoupledLink
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Coupled
open PoissonMaster.MultiJump.EvenKernel
open PoissonMaster.MultiJump.Integrals
def x : ℚ := 675471513/500000000
def width := 2*x/(1+2*x)-1/10^10
def saving := gain1+gain2
def costCap := cap1+cap2
def gV : ℚ := CoupledSide.G
def bV : ℚ := CoupledSide.B
def centreLink : ℚ := CoupledCross.S
def value (v : ℚ) : ℚ :=
  width*(B-(allFee-saving)/2+v*(removed/2+cut^2*bV+cut*centreLink))-(G+v*cut*gV)-err
def margin := min (value (val rootFloor)) (value (val (rootFloor+1)))
theorem supports : 0 < cut ∧ cut < 1/2 ∧ 2*cut < h ∧
    0 < width ∧ width < 2*x/(1+2*x) ∧ h*width < 2*(2*x-1)/(1+2*x) ∧
    x = 1350943026/10^9 ∧ x < 1350944/10^6 ∧
    (13845385 : ℚ) ≤ margin*10^16 ∧ margin*10^16 < 13845386 ∧ 0 < margin := by decide +kernel
theorem packetEffect :
    d = d2 ∧ cut = CoupledCross.a ∧ CoupledSide.d = CoupledSide.d2 ∧
    0 < gain1 ∧ gain1 < gain2 ∧
    margin-width*saving/2+2*err < 0 := by decide +kernel
end PoissonMaster.MultiJump.Coupled
