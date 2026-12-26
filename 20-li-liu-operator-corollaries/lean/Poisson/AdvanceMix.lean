import Poisson.Mixed
import Poisson.AdvanceMixKernel
import Poisson.AdvanceMixRows
import Poisson.AdvanceMixGram
import Poisson.AdvanceMixCap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000

namespace Poisson.Mixed.Marked

def lowEnd (x : ℚ) := x * (if x < 0 then Band1.hi else Band1.lo)
def highEnd (x : ℚ) := x * (if x < 0 then Band1.lo else Band1.hi)
def mass (e : ℚ → ℚ) := G + e deltaG
def benefit (e f : ℚ → ℚ) :=
  B + 2*(e deltaV + e deltaattach + e deltafirst + e deltasecond) - f deltaprice/2
def newL := lowEnd linear - 1/10^14
def newM := highEnd energy
def newSaving := 2*newL-newM
def newCap := highEnd part0 + highEnd (highEnd part1) +
  highEnd (upper 2 part2 Band1.lo Band1.hi) +
  highEnd (upper 1 part3 (1/Band1.hi) (1/Band1.lo))

theorem changes :
    bracket (lowEnd deltaG) 100772400086 ∧
    bracket (lowEnd deltaV) 36027677675 ∧
    bracket (lowEnd deltaprice) 1857217927249 ∧
    bracket (lowEnd deltaraw) 13854074250670 ∧
    bracket (lowEnd deltaattach) 84024486612 ∧
    bracket (lowEnd deltafirst) 3097564254 ∧
    bracket (lowEnd deltasecond) (-3992441303) ∧
    0 < raw + lowEnd deltaraw ∧ raw + highEnd deltaraw < 1 := by decide +kernel

theorem numbers :
    bracket (mass lowEnd) 4031267722330535 ∧ bracket (mass highEnd) 4031267722330535 ∧
    bracket (benefit lowEnd highEnd) 8840245069970311 ∧
    bracket (benefit highEnd lowEnd) 8840245069970311 ∧
    bracket newL 6078895565105 ∧ bracket newM 6081236895173 ∧
    bracket newSaving 6076554235036 ∧ bracket newCap 7216475541955 := by decide +kernel

def floorG : ℚ := 4031267722330535 / 10^15
def floorB : ℚ := 8840245069970311 / 10^15
def floorSaving : ℚ := 6339001409101 / 10^15
def ceilingAll : ℚ := 7660918312932 / 10^15
def ceilingNarrow : ℚ := 7638342582766 / 10^15
theorem rounded :
    floorG ≤ mass lowEnd ∧ mass highEnd < floorG + eps ∧
    floorB ≤ benefit lowEnd highEnd ∧ benefit highEnd lowEnd < floorB + eps ∧
    floorSaving ≤ saving - Band1.saving + newSaving ∧
    cap - cap1 + newCap < ceilingAll ∧
    commonCap - cap1 + newCap + Pairs.cap < ceilingNarrow := by decide +kernel

def point : ℚ := 418863747240 / 10^12
def widthAt (r : ℚ) := 2*r/(1+2*r)-1/10^14
def surplus (r : ℚ) := widthAt r * (floorB-eps+floorSaving/2) - floorG-2*eps
def start := (floorG+2*eps)/(2*(floorB-floorG-3*eps)+floorSaving)
def wall (u : ℚ) := (floorG-eps)/(2*(floorB+eps-floorG+1/10^7)+u)

theorem bounds :
    bracket (wall ceilingAll) 418806214625553 ∧
    bracket (wall ceilingNarrow) 418807196887722 ∧
    bracket start 418863747239710 ∧
    4188/10^4 < wall ceilingAll ∧ wall ceilingAll < wall ceilingNarrow ∧
    wall ceilingNarrow < 41885/10^5 ∧
    bracket (surplus (41885/10^5)) (-71996230430) ∧
    bracket (surplus (41886/10^5)) (-19624608588) ∧
    0 < widthAt point ∧ widthAt point < 2*point/(1+2*point) ∧
    0 < surplus point ∧ bracket (surplus point) 1425 ∧
    start < point ∧ point < 418865/10^6 ∧ point < x := by decide +kernel

def det (r d : ℚ) := (r-11013/5000+191298163/10^8*d)*(r-9*d/4)-d*(1-d)/4

theorem shortCuts :
    let q := 1+1/(2*point)
    let q₀ : ℚ := 2193705598287/10^12
    q₀ < q ∧ 0 < det q₀ (494407/10^8) ∧ det q (494406/10^8) < 0 ∧
    det q (1/203) < 0 ∧ 0 < det q₀ (1/202) ∧
    2193716277515/10^12 < (1+1/(2*(41886/10^5)):ℚ) ∧
    0 < det (2193716277515/10^12) (493814/10^8) ∧
    det (1+1/(2*(41886/10^5))) (493813/10^8) < 0 ∧
    2193744777366/10^12 < (1+1/(2*(41885/10^5)):ℚ) ∧
    0 < det (2193744777366/10^12) (492229/10^8) ∧
    det (1+1/(2*(41885/10^5))) (492228/10^8) < 0 := by decide +kernel

theorem shortRange (d : ℝ) (hd : 494407/10^8 ≤ d) (hu : d ≤ 1/2) :
    let t : ℝ := 191298163/10^8
    let r : ℝ := 2193705598287/10^12
    0 < r-11013/5000+t*d ∧ 0 < r-9*d/4 ∧
      d*(1-d)/4 < (r-11013/5000+t*d)*(r-9*d/4) := by
  dsimp
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)]

#print axioms changes
#print axioms numbers
#print axioms rounded
#print axioms bounds
#print axioms shortCuts
#print axioms shortRange

end Poisson.Mixed.Marked
