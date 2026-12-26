import PoissonMaster.MultiPacket.MixedProfile
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiPacket.Mixed
open PoissonMaster.MultiPacket.Integrals
def price : Poly := [0, 0, 0, 3415011/100000, 751237546227/10000000000, 19563995860223/5000000000, -42607494087129/10000000000, -49255072545669/2500000000, 110031894204791/2500000000, -1253752723521/39062500, 1253752723521/156250000]
def removed : ℚ := 0
theorem removedPrice : pen = mul (10^30) price ∧
    weighted (prod sq price) p cut = removed := by decide +kernel
def narrow : Poly := []
def gV : ℚ := 0
def vV : ℚ := 0
def eV : ℚ := 0
def centreLink : ℚ := 0
def x : ℚ := 83787/200000
def width : ℚ := 2*x/(1+2*x)-1/10^10
def unadjusted (v : ℚ) : ℚ :=
  width*(B+v*(removed/2+vV+2*eV+centreLink))-(G+v*gV)
def margin := min (unadjusted (val secondRoot)) (unadjusted (val (secondRoot+1)))
theorem supports : 0 < width ∧ width < 2*x/(1+2*x) ∧
    h*width < 2*x/(1+2*x) ∧
    x < 41894/10^5 ∧ margin < 0 := by decide +kernel
end PoissonMaster.MultiPacket.Mixed
