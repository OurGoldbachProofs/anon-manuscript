import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def r011_0 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 66364
  | .blank, .blank, .arrow => -259383
  | .blank, .blank, .back => 46326
  | .blank, .arrow, .blank => 20585
  | .blank, .arrow, .arrow => -51475
  | .blank, .arrow, .back => -2803
  | .blank, .back, .blank => 72554
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => -52966
  | .arrow, .blank, .blank => 20585
  | .arrow, .blank, .arrow => -51475
  | .arrow, .blank, .back => -2803
  | .arrow, .arrow, .blank => 259898
  | .arrow, .arrow, .arrow => -50414
  | .arrow, .arrow, .back => 161320
  | .arrow, .back, .blank => 87481
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 98827
  | .back, .blank, .blank => 72554
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => -52966
  | .back, .arrow, .blank => 87481
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 98827
  | .back, .back, .blank => 91043
  | .back, .back, .arrow => 0
  | .back, .back, .back => -3119

def r011_1 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 0
  | .blank, .blank, .arrow => 0
  | .blank, .blank, .back => 0
  | .blank, .arrow, .blank => 90004
  | .blank, .arrow, .arrow => -246469
  | .blank, .arrow, .back => -6484
  | .blank, .back, .blank => -47881
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 164515
  | .arrow, .blank, .blank => -90004
  | .arrow, .blank, .arrow => 246469
  | .arrow, .blank, .back => 6484
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => -502787
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 74426
  | .back, .blank, .blank => 47881
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => -164515
  | .back, .arrow, .blank => 502787
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => -74426
  | .back, .back, .blank => 0
  | .back, .back, .arrow => 0
  | .back, .back, .back => 0

def r011_2 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -549238
  | .blank, .blank, .arrow => -565164
  | .blank, .blank, .back => 546490
  | .blank, .arrow, .blank => -91173
  | .blank, .arrow, .arrow => -122305
  | .blank, .arrow, .back => -355628
  | .blank, .back, .blank => -87936
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => -169899
  | .arrow, .blank, .blank => -91173
  | .arrow, .blank, .arrow => -122305
  | .arrow, .blank, .back => -355628
  | .arrow, .arrow, .blank => -2078417
  | .arrow, .arrow, .arrow => 216196
  | .arrow, .arrow, .back => 354829
  | .arrow, .back, .blank => 812566
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 923986
  | .back, .blank, .blank => -87936
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => -169899
  | .back, .arrow, .blank => 812566
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 923986
  | .back, .back, .blank => 198421
  | .back, .back, .arrow => 0
  | .back, .back, .back => 179004

def r011_3 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -119927
  | .blank, .blank, .arrow => 121435
  | .blank, .blank, .back => 158218
  | .blank, .arrow, .blank => -541089
  | .blank, .arrow, .arrow => 1505317
  | .blank, .arrow, .back => -1076057
  | .blank, .back, .blank => -256091
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 543227
  | .arrow, .blank, .blank => -541089
  | .arrow, .blank, .arrow => 1505317
  | .arrow, .blank, .back => -1076057
  | .arrow, .arrow, .blank => 741279
  | .arrow, .arrow, .arrow => -1391753
  | .arrow, .arrow, .back => -1289194
  | .arrow, .back, .blank => 1338787
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => -478949
  | .back, .blank, .blank => -256091
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 543227
  | .back, .arrow, .blank => 1338787
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => -478949
  | .back, .back, .blank => 1201401
  | .back, .back, .arrow => 0
  | .back, .back, .back => 1843855

def r011_4 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 0
  | .blank, .blank, .arrow => 0
  | .blank, .blank, .back => 0
  | .blank, .arrow, .blank => -1934040
  | .blank, .arrow, .arrow => 524574
  | .blank, .arrow, .back => 1793652
  | .blank, .back, .blank => -1335352
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 37
  | .arrow, .blank, .blank => 1934040
  | .arrow, .blank, .arrow => -524574
  | .arrow, .blank, .back => -1793652
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => -741779
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => -1637978
  | .back, .blank, .blank => 1335352
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => -37
  | .back, .arrow, .blank => 741779
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 1637978
  | .back, .back, .blank => 0
  | .back, .back, .arrow => 0
  | .back, .back, .back => 0

def r011_5 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -2649558
  | .blank, .blank, .arrow => -1123383
  | .blank, .blank, .back => 783930
  | .blank, .arrow, .blank => -954004
  | .blank, .arrow, .arrow => -855541
  | .blank, .arrow, .back => 1026341
  | .blank, .back, .blank => 104253
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 1598547
  | .arrow, .blank, .blank => -954004
  | .arrow, .blank, .arrow => -855541
  | .arrow, .blank, .back => 1026341
  | .arrow, .arrow, .blank => 271850
  | .arrow, .arrow, .arrow => 1928356
  | .arrow, .arrow, .back => 959045
  | .arrow, .back, .blank => 393825
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => -1509554
  | .back, .blank, .blank => 104253
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 1598547
  | .back, .arrow, .blank => 393825
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => -1509554
  | .back, .back, .blank => 705387
  | .back, .back, .arrow => 0
  | .back, .back, .back => 1157428

def r011_6 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -213346
  | .blank, .blank, .arrow => -1067638
  | .blank, .blank, .back => 681165
  | .blank, .arrow, .blank => -2673703
  | .blank, .arrow, .arrow => 1786120
  | .blank, .arrow, .back => 929910
  | .blank, .back, .blank => -1460601
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 913671
  | .arrow, .blank, .blank => -2673703
  | .arrow, .blank, .arrow => 1786120
  | .arrow, .blank, .back => 929910
  | .arrow, .arrow, .blank => 475612
  | .arrow, .arrow, .arrow => -938174
  | .arrow, .arrow, .back => 1192517
  | .arrow, .back, .blank => -2186417
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 2162755
  | .back, .blank, .blank => -1460601
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 913671
  | .back, .arrow, .blank => -2186417
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 2162755
  | .back, .back, .blank => -1020600
  | .back, .back, .arrow => 0
  | .back, .back, .back => 551717

end Chc.Five
