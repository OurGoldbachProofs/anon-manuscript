import ColourChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 24000000
namespace ColourStripRight
open ColourChart
def w1 : Pol := [20570184314398153407201280, -3870235186148068061872128, -459954823588542427430912, 364961973170237733863424, 40467452418461509091328, -46059808216975241379840, -6288629330787667279872, 9577922597629592600576, 1260864532369947230208, -2157896485591203184640, -308440513710291353600, 631104947261606330368, 78906852867635429376, -166861597551101476864, -23807693888664580096, 58797499712972013568]
theorem price1 : target w1 0 0 889466557481486611644416 = true := by decide +kernel
def base1A : Pol := core w1 false
def v1A : Pol := []
def g1A : Pol := []
theorem seg1Ax0A : cover base1A 0 [50000, 51562, 52343, 52734, 53125, 56250, 62500, 75000, 100000, 112500, 118750, 125000, 150000, 175000, 200000] = true := by decide +kernel
theorem seg1Ax1A : cover base1A 200000 [250000, 262500, 275000, 300000, 400000, 600000] = true := by decide +kernel
theorem tail1A : green (twist 60 1 1 0 base1A).1 = true := by decide +kernel
def base1B : Pol := core w1 true
def v1B : Pol := []
def g1B : Pol := []
def qseg1Bx0 : Pol := patch base1B true true 0 889466557481486611644416 v1B g1B
theorem seg1Bx0A : cover qseg1Bx0 0 [33000] = true := by decide +kernel
theorem seg1Bx1A : cover base1B 33000 [53875, 56484, 57136, 57788, 59093, 64312, 74750, 116500, 121718, 126937, 137375, 158250, 179125, 200000] = true := by decide +kernel
theorem seg1Bx2A : cover base1B 200000 [250000, 262500, 275000, 300000, 400000, 600000] = true := by decide +kernel
theorem tail1B : green (twist 60 1 1 0 base1B).1 = true := by decide +kernel
end ColourStripRight
#print axioms ColourStripRight.price1
#print axioms ColourStripRight.seg1Ax0A
#print axioms ColourStripRight.seg1Ax1A
#print axioms ColourStripRight.tail1A
#print axioms ColourStripRight.seg1Bx0A
#print axioms ColourStripRight.seg1Bx1A
#print axioms ColourStripRight.seg1Bx2A
#print axioms ColourStripRight.tail1B
