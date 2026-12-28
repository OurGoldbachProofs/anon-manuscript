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

theorem cover000 (d e f : Mark) : Checked .blank .blank .blank d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict000000
  · exact fun _ => strict000001
  · exact fun _ => strict000002
  · exact fun _ => strict000010
  · exact fun _ => strict000011
  · exact fun _ => strict000012
  · exact fun _ => strict000020
  · exact fun _ => strict000021
  · exact fun _ => strict000022
  · exact fun _ => strict000100
  · exact fun _ => strict000101
  · exact fun _ => strict000102
  · exact fun _ => strict000110
  · exact fun _ => strict000111
  · exact fun _ => strict000112
  · exact fun _ => strict000120
  · exact fun h => nomatch h
  · exact fun _ => strict000122
  · exact fun _ => strict000200
  · exact fun _ => strict000201
  · exact fun _ => strict000202
  · exact fun _ => strict000210
  · exact fun _ => strict000211
  · exact fun h => nomatch h
  · exact fun _ => strict000220
  · exact fun _ => strict000221
  · exact fun _ => strict000222

theorem cover001 (d e f : Mark) : Checked .blank .blank .arrow d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict001000
  · exact fun _ => strict001001
  · exact fun _ => strict001002
  · exact fun _ => strict001010
  · exact fun _ => strict001011
  · exact fun _ => strict001012
  · exact fun _ => strict001020
  · exact fun _ => strict001021
  · exact fun _ => strict001022
  · exact fun _ => strict001100
  · exact fun _ => strict001101
  · exact fun _ => strict001102
  · exact fun _ => strict001110
  · exact fun _ => strict001111
  · exact fun _ => strict001112
  · exact fun _ => strict001120
  · exact fun h => nomatch h
  · exact fun _ => strict001122
  · exact fun _ => strict001200
  · exact fun _ => strict001201
  · exact fun _ => strict001202
  · exact fun _ => strict001210
  · exact fun _ => strict001211
  · exact fun h => nomatch h
  · exact fun _ => strict001220
  · exact fun _ => strict001221
  · exact fun _ => strict001222

theorem cover002 (d e f : Mark) : Checked .blank .blank .back d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict002000
  · exact fun _ => strict002001
  · exact fun _ => strict002002
  · exact fun _ => strict002010
  · exact fun _ => strict002011
  · exact fun _ => strict002012
  · exact fun _ => strict002020
  · exact fun _ => strict002021
  · exact fun _ => strict002022
  · exact fun _ => strict002100
  · exact fun _ => strict002101
  · exact fun _ => strict002102
  · exact fun _ => strict002110
  · exact fun _ => strict002111
  · exact fun _ => strict002112
  · exact fun _ => strict002120
  · exact fun h => nomatch h
  · exact fun _ => strict002122
  · exact fun _ => strict002200
  · exact fun _ => strict002201
  · exact fun _ => strict002202
  · exact fun _ => strict002210
  · exact fun _ => strict002211
  · exact fun h => nomatch h
  · exact fun _ => strict002220
  · exact fun _ => strict002221
  · exact fun _ => strict002222

theorem cover010 (d e f : Mark) : Checked .blank .arrow .blank d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict010000
  · exact fun _ => strict010001
  · exact fun _ => strict010002
  · exact fun _ => strict010010
  · exact fun _ => strict010011
  · exact fun _ => strict010012
  · exact fun _ => strict010020
  · exact fun _ => strict010021
  · exact fun _ => strict010022
  · exact fun _ => strict010100
  · exact fun _ => strict010101
  · exact fun _ => strict010102
  · exact fun _ => strict010110
  · exact fun _ => strict010111
  · exact fun _ => strict010112
  · exact fun _ => strict010120
  · exact fun h => nomatch h
  · exact fun _ => strict010122
  · exact fun _ => strict010200
  · exact fun _ => strict010201
  · exact fun _ => strict010202
  · exact fun _ => strict010210
  · exact fun _ => strict010211
  · exact fun h => nomatch h
  · exact fun _ => strict010220
  · exact fun _ => strict010221
  · exact fun _ => strict010222

theorem cover011 (d e f : Mark) : Checked .blank .arrow .arrow d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict011000
  · exact fun _ => strict011001
  · exact fun _ => strict011002
  · exact fun _ => strict011010
  · exact fun _ => strict011011
  · exact fun _ => strict011012
  · exact fun _ => strict011020
  · exact fun _ => strict011021
  · exact fun _ => strict011022
  · exact fun _ => strict011100
  · exact fun _ => strict011101
  · exact fun _ => strict011102
  · exact fun _ => strict011110
  · exact fun _ => strict011111
  · exact fun _ => strict011112
  · exact fun _ => strict011120
  · exact fun h => nomatch h
  · exact fun _ => strict011122
  · exact fun _ => strict011200
  · exact fun _ => strict011201
  · exact fun _ => strict011202
  · exact fun _ => strict011210
  · exact fun _ => strict011211
  · exact fun h => nomatch h
  · exact fun _ => strict011220
  · exact fun _ => strict011221
  · exact fun _ => strict011222

theorem cover012 (d e f : Mark) : Checked .blank .arrow .back d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict012000
  · exact fun h => nomatch h
  · exact fun _ => strict012002
  · exact fun _ => strict012010
  · exact fun h => nomatch h
  · exact fun _ => strict012012
  · exact fun _ => strict012020
  · exact fun h => nomatch h
  · exact fun _ => strict012022
  · exact fun _ => strict012100
  · exact fun h => nomatch h
  · exact fun _ => strict012102
  · exact fun _ => strict012110
  · exact fun h => nomatch h
  · exact fun _ => strict012112
  · exact fun _ => strict012120
  · exact fun h => nomatch h
  · exact fun _ => strict012122
  · exact fun _ => strict012200
  · exact fun h => nomatch h
  · exact fun _ => strict012202
  · exact fun _ => strict012210
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict012220
  · exact fun h => nomatch h
  · exact fun _ => strict012222

theorem cover020 (d e f : Mark) : Checked .blank .back .blank d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict020000
  · exact fun _ => strict020001
  · exact fun _ => strict020002
  · exact fun _ => strict020010
  · exact fun _ => strict020011
  · exact fun _ => strict020012
  · exact fun _ => strict020020
  · exact fun _ => strict020021
  · exact fun _ => strict020022
  · exact fun _ => strict020100
  · exact fun _ => strict020101
  · exact fun _ => strict020102
  · exact fun _ => strict020110
  · exact fun _ => strict020111
  · exact fun _ => strict020112
  · exact fun _ => strict020120
  · exact fun h => nomatch h
  · exact fun _ => strict020122
  · exact fun _ => strict020200
  · exact fun _ => strict020201
  · exact fun _ => strict020202
  · exact fun _ => strict020210
  · exact fun _ => strict020211
  · exact fun h => nomatch h
  · exact fun _ => strict020220
  · exact fun _ => strict020221
  · exact fun _ => strict020222

theorem cover021 (d e f : Mark) : Checked .blank .back .arrow d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict021000
  · exact fun _ => strict021001
  · exact fun h => nomatch h
  · exact fun _ => strict021010
  · exact fun _ => strict021011
  · exact fun h => nomatch h
  · exact fun _ => strict021020
  · exact fun _ => strict021021
  · exact fun h => nomatch h
  · exact fun _ => strict021100
  · exact fun _ => strict021101
  · exact fun h => nomatch h
  · exact fun _ => strict021110
  · exact fun _ => strict021111
  · exact fun h => nomatch h
  · exact fun _ => strict021120
  · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun _ => strict021200
  · exact fun _ => strict021201
  · exact fun h => nomatch h
  · exact fun _ => strict021210
  · exact fun _ => strict021211
  · exact fun h => nomatch h
  · exact fun _ => strict021220
  · exact fun _ => strict021221
  · exact fun h => nomatch h

theorem cover022 (d e f : Mark) : Checked .blank .back .back d e f := by
  cases d <;> cases e <;> cases f
  · exact fun _ => strict022000
  · exact fun _ => strict022001
  · exact fun _ => strict022002
  · exact fun _ => strict022010
  · exact fun _ => strict022011
  · exact fun _ => strict022012
  · exact fun _ => strict022020
  · exact fun _ => strict022021
  · exact fun _ => strict022022
  · exact fun _ => strict022100
  · exact fun _ => strict022101
  · exact fun _ => strict022102
  · exact fun _ => strict022110
  · exact fun _ => strict022111
  · exact fun _ => strict022112
  · exact fun _ => strict022120
  · exact fun h => nomatch h
  · exact fun _ => strict022122
  · exact fun _ => strict022200
  · exact fun _ => strict022201
  · exact fun _ => strict022202
  · exact fun _ => strict022210
  · exact fun _ => strict022211
  · exact fun h => nomatch h
  · exact fun _ => strict022220
  · exact fun _ => strict022221
  · exact fun _ => strict022222

end Chc
