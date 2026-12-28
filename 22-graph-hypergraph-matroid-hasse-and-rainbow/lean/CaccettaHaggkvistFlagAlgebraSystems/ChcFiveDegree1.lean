import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def w100 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 1052
  | .blank, .blank, .arrow => 21437
  | .blank, .blank, .back => 21437
  | .blank, .arrow, .blank => 1156893641561
  | .blank, .arrow, .arrow => 3364730254889
  | .blank, .arrow, .back => 3269
  | .blank, .back, .blank => 34947
  | .blank, .back, .arrow => 11952
  | .blank, .back, .back => 501363466052
  | .arrow, .blank, .blank => 1156893641557
  | .arrow, .blank, .arrow => 3269
  | .arrow, .blank, .back => 3364730254889
  | .arrow, .arrow, .blank => 1324128006081
  | .arrow, .arrow, .arrow => 1193
  | .arrow, .arrow, .back => 1193
  | .arrow, .back, .blank => 3058
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 20890
  | .back, .blank, .blank => 34947
  | .back, .blank, .arrow => 501363466052
  | .back, .blank, .back => 11952
  | .back, .arrow, .blank => 3058
  | .back, .arrow, .arrow => 20890
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 2834719
  | .back, .back, .arrow => 6604
  | .back, .back, .back => 6604

def w101 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 3997512553963
  | .blank, .blank, .arrow => 2917
  | .blank, .blank, .back => 2818
  | .blank, .arrow, .blank => 1120
  | .blank, .arrow, .arrow => 49191
  | .blank, .arrow, .back => 509
  | .blank, .back, .blank => 1120
  | .blank, .back, .arrow => 1858
  | .blank, .back, .back => 2174546656719
  | .arrow, .blank, .blank => 2818
  | .arrow, .blank, .arrow => 4014
  | .arrow, .blank, .back => 1493
  | .arrow, .arrow, .blank => 2174546656719
  | .arrow, .arrow, .arrow => 4759
  | .arrow, .arrow, .back => 865
  | .arrow, .back, .blank => 509
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 865
  | .back, .blank, .blank => 2917
  | .back, .blank, .arrow => 10166
  | .back, .blank, .back => 4014
  | .back, .arrow, .blank => 1858
  | .back, .arrow, .arrow => 2833
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 49191
  | .back, .back, .arrow => 2833
  | .back, .back, .back => 4759

def w102 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 1935407670122
  | .blank, .blank, .arrow => 1051
  | .blank, .blank, .back => 253240849802
  | .blank, .arrow, .blank => 0
  | .blank, .arrow, .arrow => 0
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 1878
  | .blank, .back, .arrow => 1151
  | .blank, .back, .back => 124426
  | .arrow, .blank, .blank => 4910
  | .arrow, .blank, .arrow => 1710
  | .arrow, .blank, .back => 4483591496152
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 1990512968917
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 3630374961088
  | .back, .blank, .blank => 3839484825125
  | .back, .blank, .arrow => 6712662083079
  | .back, .blank, .back => 266154
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 1421127975287
  | .back, .back, .arrow => 5753070197729
  | .back, .back, .back => 66171

def w110 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 3997512553963
  | .blank, .blank, .arrow => 2818
  | .blank, .blank, .back => 2917
  | .blank, .arrow, .blank => 2818
  | .blank, .arrow, .arrow => 1493
  | .blank, .arrow, .back => 4014
  | .blank, .back, .blank => 2917
  | .blank, .back, .arrow => 4014
  | .blank, .back, .back => 10166
  | .arrow, .blank, .blank => 1120
  | .arrow, .blank, .arrow => 509
  | .arrow, .blank, .back => 49191
  | .arrow, .arrow, .blank => 2174546656719
  | .arrow, .arrow, .arrow => 865
  | .arrow, .arrow, .back => 4759
  | .arrow, .back, .blank => 1858
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 2833
  | .back, .blank, .blank => 1120
  | .back, .blank, .arrow => 2174546656719
  | .back, .blank, .back => 1858
  | .back, .arrow, .blank => 509
  | .back, .arrow, .arrow => 865
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 49191
  | .back, .back, .arrow => 4759
  | .back, .back, .back => 2833

def w111 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 4802
  | .blank, .blank, .arrow => 1383
  | .blank, .blank, .back => 1383
  | .blank, .arrow, .blank => 1383
  | .blank, .arrow, .arrow => 447772952708
  | .blank, .arrow, .back => 919
  | .blank, .back, .blank => 1383
  | .blank, .back, .arrow => 919
  | .blank, .back, .back => 946
  | .arrow, .blank, .blank => 1383
  | .arrow, .blank, .arrow => 919
  | .arrow, .blank, .back => 447772952708
  | .arrow, .arrow, .blank => 946
  | .arrow, .arrow, .arrow => 661
  | .arrow, .arrow, .back => 661
  | .arrow, .back, .blank => 919
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 661
  | .back, .blank, .blank => 1383
  | .back, .blank, .arrow => 946
  | .back, .blank, .back => 919
  | .back, .arrow, .blank => 919
  | .back, .arrow, .arrow => 661
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 447772952708
  | .back, .back, .arrow => 661
  | .back, .back, .back => 661

def w112 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 6037845804288
  | .blank, .blank, .arrow => 0
  | .blank, .blank, .back => 4455062012423
  | .blank, .arrow, .blank => 0
  | .blank, .arrow, .arrow => 0
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 4455062012423
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 8597282698555
  | .arrow, .blank, .blank => 2477
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 10612
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 712
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 1226
  | .back, .blank, .blank => 2477
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 712
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 10612
  | .back, .back, .arrow => 0
  | .back, .back, .back => 1226

def w120 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 1935407670120
  | .blank, .blank, .arrow => 253240849802
  | .blank, .blank, .back => 1051
  | .blank, .arrow, .blank => 4910
  | .blank, .arrow, .arrow => 4483591496152
  | .blank, .arrow, .back => 1710
  | .blank, .back, .blank => 3839484825125
  | .blank, .back, .arrow => 266154
  | .blank, .back, .back => 6712662083079
  | .arrow, .blank, .blank => 0
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 0
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 1878
  | .back, .blank, .arrow => 124426
  | .back, .blank, .back => 1151
  | .back, .arrow, .blank => 1990512968917
  | .back, .arrow, .arrow => 3630374961088
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 1421127975287
  | .back, .back, .arrow => 66171
  | .back, .back, .back => 5753070197729

def w121 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 6037845804265
  | .blank, .blank, .arrow => 4455062012423
  | .blank, .blank, .back => 0
  | .blank, .arrow, .blank => 2477
  | .blank, .arrow, .arrow => 10612
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 2477
  | .blank, .back, .arrow => 712
  | .blank, .back, .back => 0
  | .arrow, .blank, .blank => 0
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 0
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 4455062012423
  | .back, .blank, .arrow => 8597282698555
  | .back, .blank, .back => 0
  | .back, .arrow, .blank => 712
  | .back, .arrow, .arrow => 1226
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 10612
  | .back, .back, .arrow => 1226
  | .back, .back, .back => 0

def w122 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 2619857309160
  | .blank, .blank, .arrow => 101087
  | .blank, .blank, .back => 101087
  | .blank, .arrow, .blank => 0
  | .blank, .arrow, .arrow => 0
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 2878
  | .blank, .back, .arrow => 3822309399014
  | .blank, .back, .back => 3982420254219
  | .arrow, .blank, .blank => 0
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 0
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 2878
  | .back, .blank, .arrow => 3982420254219
  | .back, .blank, .back => 3822309399014
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 1709
  | .back, .back, .arrow => 4086
  | .back, .back, .back => 4086

end Chc.Five
