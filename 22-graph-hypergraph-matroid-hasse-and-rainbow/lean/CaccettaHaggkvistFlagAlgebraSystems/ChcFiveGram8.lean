import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def r022_0 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -1
  | .blank, .blank, .arrow => 0
  | .blank, .blank, .back => 0
  | .blank, .arrow, .blank => 141
  | .blank, .arrow, .arrow => 191
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => -114
  | .blank, .back, .arrow => 15
  | .blank, .back, .back => -55
  | .arrow, .blank, .blank => -142
  | .arrow, .blank, .arrow => -192
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 1
  | .arrow, .arrow, .arrow => -1
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => -269
  | .arrow, .back, .arrow => -211
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 115
  | .back, .blank, .arrow => -15
  | .back, .blank, .back => 55
  | .back, .arrow, .blank => 267
  | .back, .arrow, .arrow => 212
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 0
  | .back, .back, .arrow => 0
  | .back, .back, .back => 0

def r022_1 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 507182
  | .blank, .blank, .arrow => -1198435
  | .blank, .blank, .back => -429584
  | .blank, .arrow, .blank => -180766
  | .blank, .arrow, .arrow => 289237
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 45354
  | .blank, .back, .arrow => 457878
  | .blank, .back, .back => 601219
  | .arrow, .blank, .blank => -180766
  | .arrow, .blank, .arrow => 289237
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 277106
  | .arrow, .arrow, .arrow => -737237
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 86411
  | .arrow, .back, .arrow => -787576
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 45354
  | .back, .blank, .arrow => 457878
  | .back, .blank, .back => 601219
  | .back, .arrow, .blank => 86411
  | .back, .arrow, .arrow => -787576
  | .back, .arrow, .back => 0
  | .back, .back, .blank => -486303
  | .back, .back, .arrow => 758016
  | .back, .back, .back => 566330

def r022_2 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 0
  | .blank, .blank, .arrow => 0
  | .blank, .blank, .back => 0
  | .blank, .arrow, .blank => -1481316
  | .blank, .arrow, .arrow => -658638
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => -1821594
  | .blank, .back, .arrow => 207474
  | .blank, .back, .back => -899472
  | .arrow, .blank, .blank => 1481316
  | .arrow, .blank, .arrow => 658638
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => -557525
  | .arrow, .back, .arrow => 352480
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 1821594
  | .back, .blank, .arrow => -207474
  | .back, .blank, .back => 899472
  | .back, .arrow, .blank => 557525
  | .back, .arrow, .arrow => -352480
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 0
  | .back, .back, .arrow => 0
  | .back, .back, .back => 0

def r022_3 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 1502955
  | .blank, .blank, .arrow => 945133
  | .blank, .blank, .back => 346946
  | .blank, .arrow, .blank => 1201758
  | .blank, .arrow, .arrow => -187026
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => -335770
  | .blank, .back, .arrow => 261331
  | .blank, .back, .back => -1432332
  | .arrow, .blank, .blank => 1201758
  | .arrow, .blank, .arrow => -187026
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => -69540
  | .arrow, .arrow, .arrow => -2407659
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => -465478
  | .arrow, .back, .arrow => -204908
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => -335770
  | .back, .blank, .arrow => 261331
  | .back, .blank, .back => -1432332
  | .back, .arrow, .blank => -465478
  | .back, .arrow, .arrow => -204908
  | .back, .arrow, .back => 0
  | .back, .back, .blank => -1121155
  | .back, .back, .arrow => -88520
  | .back, .back, .back => 175457

def r022_4 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 342435
  | .blank, .blank, .arrow => 2328103
  | .blank, .blank, .back => 954182
  | .blank, .arrow, .blank => -327732
  | .blank, .arrow, .arrow => 1420919
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 300451
  | .blank, .back, .arrow => 1517249
  | .blank, .back, .back => 680933
  | .arrow, .blank, .blank => -327732
  | .arrow, .blank, .arrow => 1420919
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => -622823
  | .arrow, .arrow, .arrow => -405190
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => -1146616
  | .arrow, .back, .arrow => -1387570
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 300451
  | .back, .blank, .arrow => 1517249
  | .back, .blank, .back => 680933
  | .back, .arrow, .blank => -1146616
  | .back, .arrow, .arrow => -1387570
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 2701182
  | .back, .back, .arrow => -928400
  | .back, .back, .back => -434169

def r022_5 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -3292930
  | .blank, .blank, .arrow => 1310824
  | .blank, .blank, .back => -1510107
  | .blank, .arrow, .blank => 421831
  | .blank, .arrow, .arrow => 2315277
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 75898
  | .blank, .back, .arrow => -388660
  | .blank, .back, .back => -2022935
  | .arrow, .blank, .blank => 421831
  | .arrow, .blank, .arrow => 2315277
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 3780823
  | .arrow, .arrow, .arrow => 1556339
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 830628
  | .arrow, .back, .arrow => -2363114
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 75898
  | .back, .blank, .arrow => -388660
  | .back, .blank, .back => -2022935
  | .back, .arrow, .blank => 830628
  | .back, .arrow, .arrow => -2363114
  | .back, .arrow, .back => 0
  | .back, .back, .blank => -1969207
  | .back, .back, .arrow => -985798
  | .back, .back, .back => 371697

end Chc.Five
