import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveGram0
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveGram1
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveGram4
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveGram5
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveGram8
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveGram13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

abbrev Row := Mark → Mark → Mark → ℤ

def rows : Mark → Mark → Mark → List Row
  | .blank, .blank, .blank => [r000_0, r000_1, r000_2, r000_3, r000_4]
  | .blank, .blank, .arrow => [r001_0, r001_1, r001_2, r001_3]
  | .blank, .arrow, .arrow => [r011_0, r011_1, r011_2, r011_3, r011_4, r011_5, r011_6]
  | .blank, .arrow, .back => [r012_0, r012_1, r012_2]
  | .blank, .back, .back => [r022_0, r022_1, r022_2, r022_3, r022_4, r022_5]
  | .arrow, .arrow, .arrow => [r111_0, r111_1, r111_2, r111_3, r111_4, r111_5]
  | _, _, _ => []

end Chc.Five
