import ColourChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 24000000
namespace ColourShortPrimal
open ColourChart
def w3 : Pol := [15127202950522337230848000, -4863246204851313442816000, -240784886328015683584000, 302219131698802524160000, 14966000429446559744000, -32714447742888124416000, -1734720377076446976000, 6049576809663515648000, 326126269666639232000, -1298194842551488000000, -89230896557988976000, 387448816950896768000, 22523572865160292000, -104267836614072928000, -5861187943738587000, 34717955714092232000]
theorem price3 : target w3 73755785420504632918016 507459354706416530096128 0 = true := by decide +kernel
def base3A : Pol := core w3 false
def v3A : Pol := [43015632139680158318592, -36937603104461803225088, 424849045433956406657024, -158918230294376963112960]
def g3A : Pol := [3234622899015602571051008, -2553243049874903703486464, 70067072707155573140881408, -44347384493970747448885248, 6670641697594909634068480, 19611964332773735391035392, 17942496490944352588136448]
def qseg3Ax0 : Pol := patch base3A false false 370 507459354706416530096128 v3A g3A
theorem seg3Ax0A : cover qseg3Ax0 37000 [38000] = true := by decide +kernel
def qseg3Ax1 : Pol := patch base3A false true 370 507459354706416530096128 v3A g3A
theorem seg3Ax1A : cover qseg3Ax1 37000 [38000] = true := by decide +kernel
def qseg3Ax2 : Pol := patch base3A false false 370 0 v3A g3A
theorem seg3Ax2A : cover qseg3Ax2 38000 [47000, 51500] = true := by decide +kernel
theorem seg3Ax2B : cover qseg3Ax2 51500 [52625, 53750] = true := by decide +kernel
theorem seg3Ax2C : cover qseg3Ax2 53750 [56000, 65000] = true := by decide +kernel
theorem seg3Ax2D : cover qseg3Ax2 65000 [69500, 71750] = true := by decide +kernel
theorem seg3Ax2E : cover qseg3Ax2 71750 [74000] = true := by decide +kernel
def qseg3Ax3 : Pol := patch base3A false true 370 0 v3A g3A
theorem seg3Ax3A : cover qseg3Ax3 38000 [74000] = true := by decide +kernel
theorem seg3Ax4A : cover base3A 74000 [105500, 113375, 121250, 137000, 168500, 184250, 200000] = true := by decide +kernel
theorem seg3Ax5A : cover base3A 200000 [250000, 262500, 275000, 300000, 400000, 600000] = true := by decide +kernel
theorem tail3A : green (twist 60 1 1 0 base3A).1 = true := by decide +kernel
def base3B : Pol := core w3 true
def v3B : Pol := [35102180456113123622912, -33720683253670084608000, 440590152598386498338816, -179633949829616654876672]
def g3B : Pol := [8852766522997721901563904, -30516079247252822782115840, 74556475662106846482661376, -18137862234783750769606656, -4914641037813680793714688, 23440069123815444045627392, 22243099195109010451726336]
def qseg3Bx0 : Pol := patch base3B true false 380 0 v3B g3B
theorem seg3Bx0A : cover qseg3Bx0 38000 [47500, 49875] = true := by decide +kernel
theorem seg3Bx0B : cover qseg3Bx0 49875 [51062, 52250] = true := by decide +kernel
theorem seg3Bx0C : cover qseg3Bx0 52250 [57000, 61750] = true := by decide +kernel
theorem seg3Bx0D : cover qseg3Bx0 61750 [66500, 71250] = true := by decide +kernel
theorem seg3Bx0E : cover qseg3Bx0 71250 [73625, 76000] = true := by decide +kernel
def qseg3Bx1 : Pol := patch base3B true true 380 0 v3B g3B
theorem seg3Bx1A : cover qseg3Bx1 38000 [76000] = true := by decide +kernel
theorem seg3Bx2A : cover base3B 76000 [107000, 122500, 138000, 169000, 200000] = true := by decide +kernel
theorem seg3Bx3A : cover base3B 200000 [250000, 262500, 275000, 300000, 400000, 600000] = true := by decide +kernel
theorem tail3B : green (twist 60 1 1 0 base3B).1 = true := by decide +kernel
end ColourShortPrimal
#print axioms ColourShortPrimal.price3
#print axioms ColourShortPrimal.seg3Ax0A
#print axioms ColourShortPrimal.seg3Ax1A
#print axioms ColourShortPrimal.seg3Ax2A
#print axioms ColourShortPrimal.seg3Ax2B
#print axioms ColourShortPrimal.seg3Ax2C
#print axioms ColourShortPrimal.seg3Ax2D
#print axioms ColourShortPrimal.seg3Ax2E
#print axioms ColourShortPrimal.seg3Ax3A
#print axioms ColourShortPrimal.seg3Ax4A
#print axioms ColourShortPrimal.seg3Ax5A
#print axioms ColourShortPrimal.tail3A
#print axioms ColourShortPrimal.seg3Bx0A
#print axioms ColourShortPrimal.seg3Bx0B
#print axioms ColourShortPrimal.seg3Bx0C
#print axioms ColourShortPrimal.seg3Bx0D
#print axioms ColourShortPrimal.seg3Bx0E
#print axioms ColourShortPrimal.seg3Bx1A
#print axioms ColourShortPrimal.seg3Bx2A
#print axioms ColourShortPrimal.seg3Bx3A
#print axioms ColourShortPrimal.tail3B
