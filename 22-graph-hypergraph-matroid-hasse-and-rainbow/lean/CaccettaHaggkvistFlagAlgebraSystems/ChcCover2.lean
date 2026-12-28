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

theorem cover200 (d e f : Mark) : Checked .back .blank .blank d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict200000
  · exact fun _ => strict200001
  · exact fun _ => strict200002
  · exact fun _ => strict200010
  · exact fun _ => strict200011
  · exact fun _ => strict200012
  · exact fun _ => strict200020
  · exact fun _ => strict200021
  · exact fun _ => strict200022
  · exact fun _ => strict200100
  · exact fun _ => strict200101
  · exact fun _ => strict200102
  · exact fun _ => strict200110
  · exact fun _ => strict200111
  · exact fun _ => strict200112
  · exact fun _ => strict200120
  · exact fun h => nomatch h
  · exact fun _ => strict200122
  · exact fun _ => strict200200
  · exact fun _ => strict200201
  · exact fun _ => strict200202
  · exact fun _ => strict200210
  · exact fun _ => strict200211
  · exact fun h => nomatch h
  · exact fun _ => strict200220
  · exact fun _ => strict200221
  · exact fun _ => strict200222

theorem cover201 (d e f : Mark) : Checked .back .blank .arrow d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict201000
  · exact fun _ => strict201001
  · exact fun _ => strict201002
  · exact fun _ => strict201010
  · exact fun _ => strict201011
  · exact fun _ => strict201012
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict201100
  · exact fun _ => strict201101
  · exact fun _ => strict201102
  · exact fun _ => strict201110
  · exact fun _ => strict201111
  · exact fun _ => strict201112
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict201200
  · exact fun _ => strict201201
  · exact fun _ => strict201202
  · exact fun _ => strict201210
  · exact fun _ => strict201211
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h

theorem cover202 (d e f : Mark) : Checked .back .blank .back d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict202000
  · exact fun _ => strict202001
  · exact fun _ => strict202002
  · exact fun _ => strict202010
  · exact fun _ => strict202011
  · exact fun _ => strict202012
  · exact fun _ => strict202020
  · exact fun _ => strict202021
  · exact fun _ => strict202022
  · exact fun _ => strict202100
  · exact fun _ => strict202101
  · exact fun _ => strict202102
  · exact fun _ => strict202110
  · exact fun _ => strict202111
  · exact fun _ => strict202112
  · exact fun _ => strict202120
  · exact fun h => nomatch h
  · exact fun _ => strict202122
  · exact fun _ => strict202200
  · exact fun _ => strict202201
  · exact fun _ => strict202202
  · exact fun _ => strict202210
  · exact fun _ => strict202211
  · exact fun h => nomatch h
  · exact fun _ => strict202220
  · exact fun _ => strict202221
  · exact fun _ => strict202222

theorem cover210 (d e f : Mark) : Checked .back .arrow .blank d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict210000
  · exact fun _ => strict210001
  · exact fun _ => strict210002
  · exact fun _ => strict210010
  · exact fun _ => strict210011
  · exact fun _ => strict210012
  · exact fun _ => strict210020
  · exact fun _ => strict210021
  · exact fun _ => strict210022
  · exact fun _ => strict210100
  · exact fun _ => strict210101
  · exact fun _ => strict210102
  · exact fun _ => strict210110
  · exact fun _ => strict210111
  · exact fun _ => strict210112
  · exact fun _ => strict210120
  · exact fun h => nomatch h
  · exact fun _ => strict210122
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h

theorem cover211 (d e f : Mark) : Checked .back .arrow .arrow d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict211000
  · exact fun _ => strict211001
  · exact fun _ => strict211002
  · exact fun _ => strict211010
  · exact fun _ => strict211011
  · exact fun _ => strict211012
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict211100
  · exact fun _ => strict211101
  · exact fun _ => strict211102
  · exact fun _ => strict211110
  · exact fun _ => strict211111
  · exact fun _ => strict211112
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
  · exact fun h => nomatch h
  · exact fun h => nomatch h

theorem cover212 (d e f : Mark) : Checked .back .arrow .back d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict212000
  · exact fun h => nomatch h
  · exact fun _ => strict212002
  · exact fun _ => strict212010
  · exact fun h => nomatch h
  · exact fun _ => strict212012
  · exact fun _ => strict212020
  · exact fun h => nomatch h
  · exact fun _ => strict212022
  · exact fun _ => strict212100
  · exact fun h => nomatch h
  · exact fun _ => strict212102
  · exact fun _ => strict212110
  · exact fun h => nomatch h
  · exact fun _ => strict212112
  · exact fun _ => strict212120
  · exact fun h => nomatch h
  · exact fun _ => strict212122
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h

theorem cover220 (d e f : Mark) : Checked .back .back .blank d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict220000
  · exact fun _ => strict220001
  · exact fun _ => strict220002
  · exact fun _ => strict220010
  · exact fun _ => strict220011
  · exact fun _ => strict220012
  · exact fun _ => strict220020
  · exact fun _ => strict220021
  · exact fun _ => strict220022
  · exact fun _ => strict220100
  · exact fun _ => strict220101
  · exact fun _ => strict220102
  · exact fun _ => strict220110
  · exact fun _ => strict220111
  · exact fun _ => strict220112
  · exact fun _ => strict220120
  · exact fun h => nomatch h
  · exact fun _ => strict220122
  · exact fun _ => strict220200
  · exact fun _ => strict220201
  · exact fun _ => strict220202
  · exact fun _ => strict220210
  · exact fun _ => strict220211
  · exact fun h => nomatch h
  · exact fun _ => strict220220
  · exact fun _ => strict220221
  · exact fun _ => strict220222

theorem cover221 (d e f : Mark) : Checked .back .back .arrow d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict221000
  · exact fun _ => strict221001
  · exact fun h => nomatch h
  · exact fun _ => strict221010
  · exact fun _ => strict221011
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict221100
  · exact fun _ => strict221101
  · exact fun h => nomatch h
  · exact fun _ => strict221110
  · exact fun _ => strict221111
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict221200
  · exact fun _ => strict221201
  · exact fun h => nomatch h
  · exact fun _ => strict221210
  · exact fun _ => strict221211
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h

theorem cover222 (d e f : Mark) : Checked .back .back .back d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict222000
  · exact fun _ => strict222001
  · exact fun _ => strict222002
  · exact fun _ => strict222010
  · exact fun _ => strict222011
  · exact fun _ => strict222012
  · exact fun _ => strict222020
  · exact fun _ => strict222021
  · exact fun _ => strict222022
  · exact fun _ => strict222100
  · exact fun _ => strict222101
  · exact fun _ => strict222102
  · exact fun _ => strict222110
  · exact fun _ => strict222111
  · exact fun _ => strict222112
  · exact fun _ => strict222120
  · exact fun h => nomatch h
  · exact fun _ => strict222122
  · exact fun _ => strict222200
  · exact fun _ => strict222201
  · exact fun _ => strict222202
  · exact fun _ => strict222210
  · exact fun _ => strict222211
  · exact fun h => nomatch h
  · exact fun _ => strict222220
  · exact fun _ => strict222221
  · exact fun _ => strict222222

end Chc
