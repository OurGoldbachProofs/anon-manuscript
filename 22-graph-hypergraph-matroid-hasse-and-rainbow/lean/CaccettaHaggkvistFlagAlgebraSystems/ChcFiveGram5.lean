import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def r012_0 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 179287
  | .blank, .blank, .arrow => -431435
  | .blank, .blank, .back => 308930
  | .blank, .arrow, .blank => 485228
  | .blank, .arrow, .arrow => -991345
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => -200671
  | .blank, .back, .arrow => -855880
  | .blank, .back, .back => 173719
  | .arrow, .blank, .blank => 1222259
  | .arrow, .blank, .arrow => -1014391
  | .arrow, .blank, .back => 183210
  | .arrow, .arrow, .blank => 753535
  | .arrow, .arrow, .arrow => -230901
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 31454
  | .arrow, .back, .arrow => -430350
  | .arrow, .back, .back => 214136
  | .back, .blank, .blank => 842118
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 11299
  | .back, .arrow, .blank => 708388
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 1668916
  | .back, .back, .arrow => 0
  | .back, .back, .back => 84443

def r012_1 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 1041718
  | .blank, .blank, .arrow => -811967
  | .blank, .blank, .back => 113739
  | .blank, .arrow, .blank => 620301
  | .blank, .arrow, .arrow => -1271563
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => -481608
  | .blank, .back, .arrow => -1292094
  | .blank, .back, .back => 215829
  | .arrow, .blank, .blank => 1456646
  | .arrow, .blank, .arrow => -499357
  | .arrow, .blank, .back => 166308
  | .arrow, .arrow, .blank => 1045858
  | .arrow, .arrow, .arrow => -792748
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => -18808
  | .arrow, .back, .arrow => -363864
  | .arrow, .back, .back => 488101
  | .back, .blank, .blank => 784577
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => -252890
  | .back, .arrow, .blank => 1157728
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => -5021200
  | .back, .back, .arrow => 0
  | .back, .back, .back => -246874

def r012_2 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -4021225
  | .blank, .blank, .arrow => 1952310
  | .blank, .blank, .back => 2642694
  | .blank, .arrow, .blank => 532079
  | .blank, .arrow, .arrow => -586247
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 1302743
  | .blank, .back, .arrow => 1030112
  | .blank, .back, .back => -1231003
  | .arrow, .blank, .blank => 1036318
  | .arrow, .blank, .arrow => -1483720
  | .arrow, .blank, .back => 700222
  | .arrow, .arrow, .blank => -671911
  | .arrow, .arrow, .arrow => 1878327
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 416937
  | .arrow, .back, .arrow => -1290446
  | .arrow, .back, .back => -1531368
  | .back, .blank, .blank => 2763957
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 1376790
  | .back, .arrow, .blank => -1511493
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => -1447565
  | .back, .back, .arrow => 0
  | .back, .back, .back => 2455280

end Chc.Five
