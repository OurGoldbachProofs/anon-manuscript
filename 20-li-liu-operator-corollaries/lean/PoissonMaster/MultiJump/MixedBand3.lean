import PoissonMaster.MultiJump.MixedBand3Integral
import PoissonMaster.MultiJump.MixedBand3Square
import PoissonMaster.MultiJump.MixedBand3Row0
import PoissonMaster.MultiJump.MixedBand3Row1
import PoissonMaster.MultiJump.MixedBand3Row2
import PoissonMaster.MultiJump.MixedBand3Row3
import PoissonMaster.MultiJump.MixedBand3Row4
import PoissonMaster.MultiJump.MixedBand3Row5
import PoissonMaster.MultiJump.MixedBand3Row6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Mixed.Band3
def weights : Tape := ((((((weights0 ++ weights1) ++ weights2) ++ weights3) ++ weights4) ++ weights5) ++ weights6)
def linearRow : Tape := ((((((linearRow0 ++ linearRow1) ++ linearRow2) ++ linearRow3) ++ linearRow4) ++ linearRow5) ++ linearRow6)
def fullRow : Tape := ((((((fullRow0 ++ fullRow1) ++ fullRow2) ++ fullRow3) ++ fullRow4) ++ fullRow5) ++ fullRow6)
def lower : ℕ := 7096708834119604341748081638
def lo : ℚ := (lower:ℚ)/10^28
def hi : ℚ := ((lower:ℚ)+1)/10^28
def L : ℚ := lo*f - 1/10^14
def M : ℚ := hi*m
def saving := 2*L-M
theorem contraction : weights.length = 7*(15*14/2) ∧ cost weights < 10^18 ∧
    projected weights linearRow f ∧ projected weights fullRow m ∧
    rootTest 3 lower = true ∧ 0 < f ∧ 0 < m ∧
    bracket L 144792103 ∧ bracket M 144792085 ∧
    bracket saving 144792121 ∧ 0 < saving := by
  obtain ⟨hw,ha,hb,hc,hx,hy⟩ := ((((((verify0.join verify1).join verify2).join verify3).join verify4).join verify5).join verify6)
  unfold projected weights linearRow fullRow
  rw [hw,ha,hb,hc,hx,hy]
  decide +kernel

end PoissonMaster.MultiJump.Mixed.Band3
