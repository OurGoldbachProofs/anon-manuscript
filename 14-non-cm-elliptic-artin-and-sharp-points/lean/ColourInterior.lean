import ColourChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 24000000
namespace ColourInterior
open ColourChart
def w4 : Pol := [16170443543885111099392000, -4898630294837543305216000, -254861069706877632512000, 294933711952397402112000, 23194910769159176192000, -30913180587054305280000, -3819526016316519424000, 5518264963562842112000, 882717567540139136000, -1143211588591329792000, -261748190252213440000, 340320669810394496000, 71519345890363600000, -91196370186591792000, -20591373314649300000, 31528314203986736000]
theorem price4 : target w4 76635208807979467931648 0 0 = true := by decide +kernel
def base4A : Pol := core w4 false
def v4A : Pol := [70377701765651672072192, -116290419866958213152768, 508177269212442668302336, -173078988119802531282944]
def g4A : Pol := [22432240131086941490774016, -84056301122175662045528064, 180169358354240560112336896, -99928011226006516412710912, 4242320198137941904588800, 4065958964314739795034112, 54279338704765487285272576]
def qseg4Ax0 : Pol := patch base4A false false 380 0 v4A g4A
theorem seg4Ax0A : cover qseg4Ax0 38000 [47500, 52250] = true := by decide +kernel
theorem seg4Ax0B : cover qseg4Ax0 52250 [57000, 59375] = true := by decide +kernel
theorem seg4Ax0C : cover qseg4Ax0 59375 [61750, 66500] = true := by decide +kernel
theorem seg4Ax0D : cover qseg4Ax0 66500 [71250, 73625] = true := by decide +kernel
theorem seg4Ax0E : cover qseg4Ax0 73625 [76000] = true := by decide +kernel
def qseg4Ax1 : Pol := patch base4A false true 380 0 v4A g4A
theorem seg4Ax1A : cover qseg4Ax1 38000 [76000] = true := by decide +kernel
theorem seg4Ax2A : cover base4A 76000 [107000, 114750, 122500, 138000, 169000, 200000] = true := by decide +kernel
theorem seg4Ax3A : cover base4A 200000 [250000, 262500, 275000, 300000, 400000, 600000] = true := by decide +kernel
theorem tail4A : green (twist 60 1 1 0 base4A).1 = true := by decide +kernel
def base4B : Pol := core w4 true
def v4B : Pol := [26115355402519529390080, -72565155301342884921344, 526648397050821849645056, -210265033426836813512704]
def g4B : Pol := [8894995854835494173016064, -40042394091716926934876160, 96025751064182219396349952, -34221238337918884590387200, -1421246629508192543965184, 20724820101740638670684160, 28544501108782296710774784]
def qseg4Bx0 : Pol := patch base4B true false 380 0 v4B g4B
theorem seg4Bx0A : cover qseg4Bx0 38000 [47500, 49875] = true := by decide +kernel
theorem seg4Bx0B : cover qseg4Bx0 49875 [51062, 52250] = true := by decide +kernel
theorem seg4Bx0C : cover qseg4Bx0 52250 [57000, 61750] = true := by decide +kernel
theorem seg4Bx0D : cover qseg4Bx0 61750 [66500, 71250] = true := by decide +kernel
theorem seg4Bx0E : cover qseg4Bx0 71250 [76000] = true := by decide +kernel
def qseg4Bx1 : Pol := patch base4B true true 380 0 v4B g4B
theorem seg4Bx1A : cover qseg4Bx1 38000 [76000] = true := by decide +kernel
theorem seg4Bx2A : cover base4B 76000 [107000, 122500, 138000, 169000, 200000] = true := by decide +kernel
theorem seg4Bx3A : cover base4B 200000 [250000, 275000, 300000, 400000, 600000] = true := by decide +kernel
theorem tail4B : green (twist 60 1 1 0 base4B).1 = true := by decide +kernel
end ColourInterior
#print axioms ColourInterior.price4
#print axioms ColourInterior.seg4Ax0A
#print axioms ColourInterior.seg4Ax0B
#print axioms ColourInterior.seg4Ax0C
#print axioms ColourInterior.seg4Ax0D
#print axioms ColourInterior.seg4Ax0E
#print axioms ColourInterior.seg4Ax1A
#print axioms ColourInterior.seg4Ax2A
#print axioms ColourInterior.seg4Ax3A
#print axioms ColourInterior.tail4A
#print axioms ColourInterior.seg4Bx0A
#print axioms ColourInterior.seg4Bx0B
#print axioms ColourInterior.seg4Bx0C
#print axioms ColourInterior.seg4Bx0D
#print axioms ColourInterior.seg4Bx0E
#print axioms ColourInterior.seg4Bx1A
#print axioms ColourInterior.seg4Bx2A
#print axioms ColourInterior.seg4Bx3A
#print axioms ColourInterior.tail4B
