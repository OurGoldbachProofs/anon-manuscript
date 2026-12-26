import ColourChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 24000000
namespace ColourSmallDual
open ColourChart
def w2 : Pol := [16175878932139855577088000, -4486320975861157199872000, -145041713827879043072000, 299945199733191933952000, 6736160614122728448000, -33689140427059122176000, -894573415549158400000, 6428007764252519424000, 167099926467967552000, -1400849893230185728000, -37206843759675128000, 414027854196193664000, 9734698111156844000, -110550346404948560000, -3087911357098940000, 36766600405974696000]
theorem price2 : target w2 48159147129297044504576 0 242720003270295968284672 = true := by decide +kernel
def base2A : Pol := core w2 false
def v2A : Pol := [-427096873793919909888, 189650920073508778147840, 68002372470003032129536, 20444709280357627723776]
def g2A : Pol := [23760173142708745928704000, -64983389361763131680882688, 160243121135526306100805632, -102635533378612701291347968, 11438215151886561666138112, -14946249764912468856930304, 58015649341810737919557632]
def qseg2Ax0 : Pol := patch base2A false false 370 0 v2A g2A
theorem seg2Ax0A : cover qseg2Ax0 37000 [46250, 50875] = true := by decide +kernel
theorem seg2Ax0B : cover qseg2Ax0 50875 [53187, 55500] = true := by decide +kernel
theorem seg2Ax0C : cover qseg2Ax0 55500 [57812, 60125] = true := by decide +kernel
theorem seg2Ax0D : cover qseg2Ax0 60125 [64750, 69375] = true := by decide +kernel
theorem seg2Ax0E : cover qseg2Ax0 69375 [71687, 72843] = true := by decide +kernel
theorem seg2Ax0F : cover qseg2Ax0 72843 [74000] = true := by decide +kernel
def qseg2Ax1 : Pol := patch base2A false true 370 0 v2A g2A
theorem seg2Ax1A : cover qseg2Ax1 37000 [74000] = true := by decide +kernel
theorem seg2Ax2A : cover base2A 74000 [105500, 113375, 121250, 137000, 168500, 184250, 200000] = true := by decide +kernel
theorem seg2Ax3A : cover base2A 200000 [250000, 262500, 275000, 300000, 400000, 600000] = true := by decide +kernel
theorem tail2A : green (twist 60 1 1 0 base2A).1 = true := by decide +kernel
def base2B : Pol := core w2 true
def v2B : Pol := [85189460379531317608448, -364445080261525283799040, 386506902292321844330496, -27847552087426240348160]
def g2B : Pol := [15294847311216332943392768, -79704263170027701825175552, 135242716756523746295021568, -63017562217380028547596288, -12059323256099313727569920, 19709377170626567240417280, 16057001603777146942128128]
def qseg2Bx0 : Pol := patch base2B true false 330 242720003270295968284672 v2B g2B
theorem seg2Bx0A : cover qseg2Bx0 33000 [38000] = true := by decide +kernel
def qseg2Bx1 : Pol := patch base2B true true 330 242720003270295968284672 v2B g2B
theorem seg2Bx1A : cover qseg2Bx1 33000 [38000] = true := by decide +kernel
def qseg2Bx2 : Pol := patch base2B true false 330 0 v2B g2B
theorem seg2Bx2A : cover qseg2Bx2 38000 [52000, 53750] = true := by decide +kernel
theorem seg2Bx2B : cover qseg2Bx2 53750 [55500, 59000] = true := by decide +kernel
theorem seg2Bx2C : cover qseg2Bx2 59000 [62500, 64250] = true := by decide +kernel
theorem seg2Bx2D : cover qseg2Bx2 64250 [66000] = true := by decide +kernel
def qseg2Bx3 : Pol := patch base2B true true 330 0 v2B g2B
theorem seg2Bx3A : cover qseg2Bx3 38000 [66000] = true := by decide +kernel
theorem seg2Bx4A : cover base2B 66000 [99500, 116250, 124625, 133000, 166500, 183250, 200000] = true := by decide +kernel
theorem seg2Bx5A : cover base2B 200000 [250000, 262500, 275000, 300000, 400000, 600000] = true := by decide +kernel
theorem tail2B : green (twist 60 1 1 0 base2B).1 = true := by decide +kernel
end ColourSmallDual
#print axioms ColourSmallDual.price2
#print axioms ColourSmallDual.seg2Ax0A
#print axioms ColourSmallDual.seg2Ax0B
#print axioms ColourSmallDual.seg2Ax0C
#print axioms ColourSmallDual.seg2Ax0D
#print axioms ColourSmallDual.seg2Ax0E
#print axioms ColourSmallDual.seg2Ax0F
#print axioms ColourSmallDual.seg2Ax1A
#print axioms ColourSmallDual.seg2Ax2A
#print axioms ColourSmallDual.seg2Ax3A
#print axioms ColourSmallDual.tail2A
#print axioms ColourSmallDual.seg2Bx0A
#print axioms ColourSmallDual.seg2Bx1A
#print axioms ColourSmallDual.seg2Bx2A
#print axioms ColourSmallDual.seg2Bx2B
#print axioms ColourSmallDual.seg2Bx2C
#print axioms ColourSmallDual.seg2Bx2D
#print axioms ColourSmallDual.seg2Bx3A
#print axioms ColourSmallDual.seg2Bx4A
#print axioms ColourSmallDual.seg2Bx5A
#print axioms ColourSmallDual.tail2B
