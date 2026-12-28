import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveDegree0
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveDegree1
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveDegree2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def w : Mark → Mark → Mark → Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => w000
  | .blank, .blank, .arrow => w001
  | .blank, .blank, .back => w002
  | .blank, .arrow, .blank => w010
  | .blank, .arrow, .arrow => w011
  | .blank, .arrow, .back => w012
  | .blank, .back, .blank => w020
  | .blank, .back, .arrow => w021
  | .blank, .back, .back => w022
  | .arrow, .blank, .blank => w100
  | .arrow, .blank, .arrow => w101
  | .arrow, .blank, .back => w102
  | .arrow, .arrow, .blank => w110
  | .arrow, .arrow, .arrow => w111
  | .arrow, .arrow, .back => w112
  | .arrow, .back, .blank => w120
  | .arrow, .back, .arrow => w121
  | .arrow, .back, .back => w122
  | .back, .blank, .blank => w200
  | .back, .blank, .arrow => w201
  | .back, .blank, .back => w202
  | .back, .arrow, .blank => w210
  | .back, .arrow, .arrow => w211
  | .back, .arrow, .back => w212
  | .back, .back, .blank => w220
  | .back, .back, .arrow => w221
  | .back, .back, .back => w222

def i30 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 269
  | .blank, .blank, .arrow => 4348
  | .blank, .blank, .back => 1663546757524
  | .blank, .arrow, .blank => 4348
  | .blank, .arrow, .arrow => 10695
  | .blank, .arrow, .back => 18755
  | .blank, .back, .blank => 1663546757524
  | .blank, .back, .arrow => 18755
  | .blank, .back, .back => 844
  | .arrow, .blank, .blank => 0
  | .arrow, .blank, .arrow => 1395
  | .arrow, .blank, .back => 12963966867700
  | .arrow, .arrow, .blank => 1553908658036
  | .arrow, .arrow, .arrow => 313
  | .arrow, .arrow, .back => 10304605234560
  | .arrow, .back, .blank => 6191930844297
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 140
  | .back, .blank, .blank => 0
  | .back, .blank, .arrow => 1553908658035
  | .back, .blank, .back => 6191930844297
  | .back, .arrow, .blank => 1395
  | .back, .arrow, .arrow => 313
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 12963966867700
  | .back, .back, .arrow => 10304605234560
  | .back, .back, .back => 140

def i31 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 628
  | .blank, .blank, .arrow => 1857
  | .blank, .blank, .back => 0
  | .blank, .arrow, .blank => 1857
  | .blank, .arrow, .arrow => 241
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 0
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 0
  | .arrow, .blank, .blank => 130
  | .arrow, .blank, .arrow => 1678
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 753
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 0
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 130
  | .back, .blank, .arrow => 753
  | .back, .blank, .back => 0
  | .back, .arrow, .blank => 1678
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 0
  | .back, .back, .arrow => 0
  | .back, .back, .back => 0

def i32 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 3201
  | .blank, .blank, .arrow => 4263684327007
  | .blank, .blank, .back => 1693
  | .blank, .arrow, .blank => 4263684327007
  | .blank, .arrow, .arrow => 799
  | .blank, .arrow, .back => 1494
  | .blank, .back, .blank => 1693
  | .blank, .back, .arrow => 1494
  | .blank, .back, .back => 408
  | .arrow, .blank, .blank => 2293
  | .arrow, .blank, .arrow => 3744
  | .arrow, .blank, .back => 628
  | .arrow, .arrow, .blank => 5698017023142
  | .arrow, .arrow, .arrow => 207
  | .arrow, .arrow, .back => 528
  | .arrow, .back, .blank => 1193
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 2293
  | .back, .blank, .arrow => 5698017023142
  | .back, .blank, .back => 1193
  | .back, .arrow, .blank => 3744
  | .back, .arrow, .arrow => 207
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 628
  | .back, .back, .arrow => 528
  | .back, .back, .back => 0

def i3 : Mark → Mark → Mark → Mark → ℕ
  | .blank => i30
  | .arrow => i31
  | .back => i32

def i4 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 7706
  | .blank, .blank, .arrow => 5463892958765
  | .blank, .blank, .back => 5463892958765
  | .blank, .arrow, .blank => 5463892958765
  | .blank, .arrow, .arrow => 13968440001008
  | .blank, .arrow, .back => 4944128633519
  | .blank, .back, .blank => 5463892958765
  | .blank, .back, .arrow => 4944128633519
  | .blank, .back, .back => 7508601944214
  | .arrow, .blank, .blank => 5463892958765
  | .arrow, .blank, .arrow => 4944128633519
  | .arrow, .blank, .back => 13968440001008
  | .arrow, .arrow, .blank => 7508601944214
  | .arrow, .arrow, .arrow => 4153837583427
  | .arrow, .arrow, .back => 4153837583427
  | .arrow, .back, .blank => 4944128633519
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 4153837583427
  | .back, .blank, .blank => 5463892958765
  | .back, .blank, .arrow => 7508601944214
  | .back, .blank, .back => 4944128633519
  | .back, .arrow, .blank => 4944128633519
  | .back, .arrow, .arrow => 4153837583427
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 13968440001008
  | .back, .back, .arrow => 4153837583427
  | .back, .back, .back => 4153837583888

end Chc.Five
