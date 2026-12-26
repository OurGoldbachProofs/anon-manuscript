import CondensedCrown.UpperThree0
import CondensedCrown.UpperThree1
import CondensedCrown.UpperThree2
import CondensedCrown.UpperThree3
import CondensedCrown.UpperThree4
import CondensedCrown.UpperThree5
import CondensedCrown.UpperThree6
import CondensedCrown.UpperThree7
import CondensedCrown.UpperThree8

noncomputable section
namespace CondensedCrown.Cut
open CondensedApex.Roll (line slope3 base bonus)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000

theorem allThree {w : ℝ} (h : 2280000/100000000 ≤ w)
    (h' : w ≤ 5180000/100000000) : ThreeBand w := by
  rcases le_total w (2500000/100000000) with hl|ha0
  · exact bandThree0 h hl
  rcases le_total w (820000/10000000/3) with hl|ha1
  · exact bandThree1 ha0 hl
  rcases le_total w (3000000/100000000) with hl|ha2
  · exact bandThree2 ha1 hl
  rcases le_total w (3500000/100000000) with hl|ha3
  · exact bandThree3 ha2 hl
  rcases le_total w (4000000/100000000) with hl|ha4
  · exact bandThree4 ha3 hl
  rcases le_total w (4500000/100000000) with hl|ha5
  · exact bandThree5 ha4 hl
  rcases le_total w (1450000/10000000/3) with hl|ha6
  · exact bandThree6 ha5 hl
  rcases le_total w (1510000/10000000/3) with hl|ha7
  · exact bandThree7 ha6 hl
  exact bandThree8 ha7 h'

end CondensedCrown.Cut
