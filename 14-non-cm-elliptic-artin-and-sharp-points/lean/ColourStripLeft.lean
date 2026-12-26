import ColourChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 24000000
namespace ColourStripLeft
open ColourChart
def w0 : Pol := [13309204005000251260796928, -3846227182383980099928064, -176936582774698603970560, 349493320144188229025792, 2454630919728470687744, -43775541436565178810368, 939827619831698161664, 8959878899380919468032, -360449040551554646016, -2003292312005787779072, 116619702465312325632, 583995572626801623040, -35142318143769387008, -154521240373728739328, 11822992110172526592, 53220885516050194432]
theorem price0 : target w0 0 795662454359649161314304 0 = true := by decide +kernel
def base0A : Pol := core w0 false
def v0A : Pol := []
def g0A : Pol := []
def qseg0Ax0 : Pol := patch base0A false true 0 795662454359649161314304 v0A g0A
theorem seg0Ax0A : cover qseg0Ax0 0 [37000] = true := by decide +kernel
theorem seg0Ax1A : cover base0A 37000 [47187, 52281, 54828, 55464, 55782, 56101, 57375, 77750, 118500, 128687, 138875, 159250, 179625, 200000] = true := by decide +kernel
theorem seg0Ax2A : cover base0A 200000 [250000, 262500, 275000, 300000, 400000, 600000] = true := by decide +kernel
theorem tail0A : green (twist 60 1 1 0 base0A).1 = true := by decide +kernel
def base0B : Pol := core w0 true
def v0B : Pol := []
def g0B : Pol := []
theorem seg0Bx0A : cover base0B 0 [50000, 53125, 53515, 53906, 54687, 56250, 62500, 75000, 100000, 112500, 118750, 125000, 150000, 175000, 200000] = true := by decide +kernel
theorem seg0Bx1A : cover base0B 200000 [250000, 262500, 275000, 300000, 400000, 600000] = true := by decide +kernel
theorem tail0B : green (twist 60 1 1 0 base0B).1 = true := by decide +kernel
end ColourStripLeft
#print axioms ColourStripLeft.price0
#print axioms ColourStripLeft.seg0Ax0A
#print axioms ColourStripLeft.seg0Ax1A
#print axioms ColourStripLeft.seg0Ax2A
#print axioms ColourStripLeft.tail0A
#print axioms ColourStripLeft.seg0Bx0A
#print axioms ColourStripLeft.seg0Bx1A
#print axioms ColourStripLeft.tail0B
