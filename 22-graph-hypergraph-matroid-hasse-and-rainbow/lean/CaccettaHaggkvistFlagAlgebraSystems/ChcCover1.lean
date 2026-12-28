import CaccettaHaggkvistFlagAlgebraSystems.ChcClass00
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass01
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass02
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass03
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass04
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass05
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass06
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass07
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass08
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass09
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass10
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass11
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass12
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass13
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass14
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass15
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass16
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass17
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass18
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass19
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass20
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass21
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass22
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass23
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass24
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass25
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass26
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass27
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass28
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass29
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass30
import CaccettaHaggkvistFlagAlgebraSystems.ChcClass31

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

theorem cover100 (d e f : Mark) : Checked .arrow .blank .blank d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict100000
  · exact fun _ => strict100001
  · exact fun _ => strict100002
  · exact fun _ => strict100010
  · exact fun _ => strict100011
  · exact fun _ => strict100012
  · exact fun _ => strict100020
  · exact fun _ => strict100021
  · exact fun _ => strict100022
  · exact fun _ => strict100100
  · exact fun _ => strict100101
  · exact fun _ => strict100102
  · exact fun _ => strict100110
  · exact fun _ => strict100111
  · exact fun _ => strict100112
  · exact fun _ => strict100120
  · exact fun h => nomatch h
  · exact fun _ => strict100122
  · exact fun _ => strict100200
  · exact fun _ => strict100201
  · exact fun _ => strict100202
  · exact fun _ => strict100210
  · exact fun _ => strict100211
  · exact fun h => nomatch h
  · exact fun _ => strict100220
  · exact fun _ => strict100221
  · exact fun _ => strict100222

theorem cover101 (d e f : Mark) : Checked .arrow .blank .arrow d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict101000
  · exact fun _ => strict101001
  · exact fun _ => strict101002
  · exact fun _ => strict101010
  · exact fun _ => strict101011
  · exact fun _ => strict101012
  · exact fun _ => strict101020
  · exact fun _ => strict101021
  · exact fun _ => strict101022
  · exact fun _ => strict101100
  · exact fun _ => strict101101
  · exact fun _ => strict101102
  · exact fun _ => strict101110
  · exact fun _ => strict101111
  · exact fun _ => strict101112
  · exact fun _ => strict101120
  · exact fun h => nomatch h
  · exact fun _ => strict101122
  · exact fun _ => strict101200
  · exact fun _ => strict101201
  · exact fun _ => strict101202
  · exact fun _ => strict101210
  · exact fun _ => strict101211
  · exact fun h => nomatch h
  · exact fun _ => strict101220
  · exact fun _ => strict101221
  · exact fun _ => strict101222

theorem cover102 (d e f : Mark) : Checked .arrow .blank .back d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict102000
  · exact fun _ => strict102001
  · exact fun _ => strict102002
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict102020
  · exact fun _ => strict102021
  · exact fun _ => strict102022
  · exact fun _ => strict102100
  · exact fun _ => strict102101
  · exact fun _ => strict102102
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict102120
  · exact fun h => nomatch h
  · exact fun _ => strict102122
  · exact fun _ => strict102200
  · exact fun _ => strict102201
  · exact fun _ => strict102202
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict102220
  · exact fun _ => strict102221
  · exact fun _ => strict102222

theorem cover110 (d e f : Mark) : Checked .arrow .arrow .blank d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict110000
  · exact fun _ => strict110001
  · exact fun _ => strict110002
  · exact fun _ => strict110010
  · exact fun _ => strict110011
  · exact fun _ => strict110012
  · exact fun _ => strict110020
  · exact fun _ => strict110021
  · exact fun _ => strict110022
  · exact fun _ => strict110100
  · exact fun _ => strict110101
  · exact fun _ => strict110102
  · exact fun _ => strict110110
  · exact fun _ => strict110111
  · exact fun _ => strict110112
  · exact fun _ => strict110120
  · exact fun h => nomatch h
  · exact fun _ => strict110122
  · exact fun _ => strict110200
  · exact fun _ => strict110201
  · exact fun _ => strict110202
  · exact fun _ => strict110210
  · exact fun _ => strict110211
  · exact fun h => nomatch h
  · exact fun _ => strict110220
  · exact fun _ => strict110221
  · exact fun _ => strict110222

theorem cover111 (d e f : Mark) : Checked .arrow .arrow .arrow d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict111000
  · exact fun _ => strict111001
  · exact fun _ => strict111002
  · exact fun _ => strict111010
  · exact fun _ => strict111011
  · exact fun _ => strict111012
  · exact fun _ => strict111020
  · exact fun _ => strict111021
  · exact fun _ => strict111022
  · exact fun _ => strict111100
  · exact fun _ => strict111101
  · exact fun _ => strict111102
  · exact fun _ => strict111110
  · exact fun _ => strict111111
  · exact fun _ => strict111112
  · exact fun _ => strict111120
  · exact fun h => nomatch h
  · exact fun _ => strict111122
  · exact fun _ => strict111200
  · exact fun _ => strict111201
  · exact fun _ => strict111202
  · exact fun _ => strict111210
  · exact fun _ => strict111211
  · exact fun h => nomatch h
  · exact fun _ => strict111220
  · exact fun _ => strict111221
  · exact fun _ => strict111222

theorem cover112 (d e f : Mark) : Checked .arrow .arrow .back d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict112000
  · exact fun h => nomatch h
  · exact fun _ => strict112002
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict112020
  · exact fun h => nomatch h
  · exact fun _ => strict112022
  · exact fun _ => strict112100
  · exact fun h => nomatch h
  · exact fun _ => strict112102
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict112120
  · exact fun h => nomatch h
  · exact fun _ => strict112122
  · exact fun _ => strict112200
  · exact fun h => nomatch h
  · exact fun _ => strict112202
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict112220
  · exact fun h => nomatch h
  · exact fun _ => strict112222

theorem cover120 (d e f : Mark) : Checked .arrow .back .blank d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict120000
  · exact fun _ => strict120001
  · exact fun _ => strict120002
  · exact fun _ => strict120010
  · exact fun _ => strict120011
  · exact fun _ => strict120012
  · exact fun _ => strict120020
  · exact fun _ => strict120021
  · exact fun _ => strict120022
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict120200
  · exact fun _ => strict120201
  · exact fun _ => strict120202
  · exact fun _ => strict120210
  · exact fun _ => strict120211
  · exact fun h => nomatch h
  · exact fun _ => strict120220
  · exact fun _ => strict120221
  · exact fun _ => strict120222

theorem cover121 (d e f : Mark) : Checked .arrow .back .arrow d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict121000
  · exact fun _ => strict121001
  · exact fun h => nomatch h
  · exact fun _ => strict121010
  · exact fun _ => strict121011
  · exact fun h => nomatch h
  · exact fun _ => strict121020
  · exact fun _ => strict121021
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict121200
  · exact fun _ => strict121201
  · exact fun h => nomatch h
  · exact fun _ => strict121210
  · exact fun _ => strict121211
  · exact fun h => nomatch h
  · exact fun _ => strict121220
  · exact fun _ => strict121221
  · exact fun h => nomatch h

theorem cover122 (d e f : Mark) : Checked .arrow .back .back d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict122000
  · exact fun _ => strict122001
  · exact fun _ => strict122002
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict122020
  · exact fun _ => strict122021
  · exact fun _ => strict122022
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict122200
  · exact fun _ => strict122201
  · exact fun _ => strict122202
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict122220
  · exact fun _ => strict122221
  · exact fun _ => strict122222

end Chc
