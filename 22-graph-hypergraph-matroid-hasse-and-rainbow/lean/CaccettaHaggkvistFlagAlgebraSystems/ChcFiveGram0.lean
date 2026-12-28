import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def r000_0 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -267448
  | .blank, .blank, .arrow => 10654
  | .blank, .blank, .back => 340367
  | .blank, .arrow, .blank => 10654
  | .blank, .arrow, .arrow => -291193
  | .blank, .arrow, .back => -2032
  | .blank, .back, .blank => 340367
  | .blank, .back, .arrow => -2032
  | .blank, .back, .back => 80185
  | .arrow, .blank, .blank => 10654
  | .arrow, .blank, .arrow => -291193
  | .arrow, .blank, .back => -2032
  | .arrow, .arrow, .blank => -291193
  | .arrow, .arrow, .arrow => 714688
  | .arrow, .arrow, .back => -44920
  | .arrow, .back, .blank => -2032
  | .arrow, .back, .arrow => -44920
  | .arrow, .back, .back => -132667
  | .back, .blank, .blank => 340367
  | .back, .blank, .arrow => -2032
  | .back, .blank, .back => 80185
  | .back, .arrow, .blank => -2032
  | .back, .arrow, .arrow => -44920
  | .back, .arrow, .back => -132667
  | .back, .back, .blank => 80185
  | .back, .back, .arrow => -132667
  | .back, .back, .back => -439918

def r000_1 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -571521
  | .blank, .blank, .arrow => 23134
  | .blank, .blank, .back => 414791
  | .blank, .arrow, .blank => 23134
  | .blank, .arrow, .arrow => -509541
  | .blank, .arrow, .back => -7623
  | .blank, .back, .blank => 414791
  | .blank, .back, .arrow => -7623
  | .blank, .back, .back => -168536
  | .arrow, .blank, .blank => 23134
  | .arrow, .blank, .arrow => -509541
  | .arrow, .blank, .back => -7623
  | .arrow, .arrow, .blank => -509541
  | .arrow, .arrow, .arrow => -382485
  | .arrow, .arrow, .back => -35717
  | .arrow, .back, .blank => -7623
  | .arrow, .back, .arrow => -35717
  | .arrow, .back, .back => -73002
  | .back, .blank, .blank => 414791
  | .back, .blank, .arrow => -7623
  | .back, .blank, .back => -168536
  | .back, .arrow, .blank => -7623
  | .back, .arrow, .arrow => -35717
  | .back, .arrow, .back => -73002
  | .back, .back, .blank => -168536
  | .back, .back, .arrow => -73002
  | .back, .back, .back => 1687405

def r000_2 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 0
  | .blank, .blank, .arrow => 178351
  | .blank, .blank, .back => 816458
  | .blank, .arrow, .blank => -23515
  | .blank, .arrow, .arrow => 112701
  | .blank, .arrow, .back => -385495
  | .blank, .back, .blank => -107649
  | .blank, .back, .arrow => -248946
  | .blank, .back, .back => 850873
  | .arrow, .blank, .blank => -154835
  | .arrow, .blank, .arrow => 17116
  | .arrow, .blank, .back => -160866
  | .arrow, .arrow, .blank => -129817
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 456692
  | .arrow, .back, .blank => 320983
  | .arrow, .back, .arrow => -60214
  | .arrow, .back, .back => 851172
  | .back, .blank, .blank => -708810
  | .back, .blank, .arrow => 64512
  | .back, .blank, .back => 129224
  | .back, .arrow, .blank => 409812
  | .back, .arrow, .arrow => -396478
  | .back, .arrow, .back => 129270
  | .back, .back, .blank => -980097
  | .back, .back, .arrow => -980442
  | .back, .back, .back => 0

def r000_3 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 0
  | .blank, .blank, .arrow => 75818
  | .blank, .blank, .back => 347081
  | .blank, .arrow, .blank => -192365
  | .blank, .arrow, .arrow => -84832
  | .blank, .arrow, .back => 148074
  | .blank, .back, .blank => -880614
  | .blank, .back, .arrow => 329481
  | .blank, .back, .back => -640467
  | .arrow, .blank, .blank => 116547
  | .arrow, .blank, .arrow => 140018
  | .arrow, .blank, .back => -380334
  | .arrow, .arrow, .blank => -55186
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 194142
  | .arrow, .back, .blank => 259811
  | .arrow, .back, .arrow => -492578
  | .arrow, .back, .back => -640692
  | .back, .blank, .blank => 533533
  | .back, .blank, .arrow => -407885
  | .back, .blank, .back => 1057111
  | .back, .arrow, .blank => 50853
  | .back, .arrow, .arrow => 298436
  | .back, .arrow, .back => 1057483
  | .back, .back, .blank => -416644
  | .back, .back, .arrow => -416791
  | .back, .back, .back => 0

def r000_4 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -1689400
  | .blank, .blank, .arrow => -630610
  | .blank, .blank, .back => -697413
  | .blank, .arrow, .blank => -630610
  | .blank, .arrow, .arrow => 291017
  | .blank, .arrow, .back => -27736
  | .blank, .back, .blank => -697413
  | .blank, .back, .arrow => -27736
  | .blank, .back, .back => -520661
  | .arrow, .blank, .blank => -630610
  | .arrow, .blank, .arrow => 291017
  | .arrow, .blank, .back => -27736
  | .arrow, .arrow, .blank => 291017
  | .arrow, .arrow, .arrow => 1602679
  | .arrow, .arrow, .back => 1094148
  | .arrow, .back, .blank => -27736
  | .arrow, .back, .arrow => 1094148
  | .arrow, .back, .back => 252778
  | .back, .blank, .blank => -697413
  | .back, .blank, .arrow => -27736
  | .back, .blank, .back => -520661
  | .back, .arrow, .blank => -27736
  | .back, .arrow, .arrow => 1094148
  | .back, .arrow, .back => 252778
  | .back, .back, .blank => -520661
  | .back, .back, .arrow => 252778
  | .back, .back, .back => 540484

end Chc.Five
