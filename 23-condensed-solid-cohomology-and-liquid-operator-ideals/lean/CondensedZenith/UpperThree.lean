import CondensedZenith.UpperThree0
import CondensedZenith.UpperThree1
import CondensedZenith.UpperThree2
import CondensedZenith.UpperThree3
import CondensedZenith.UpperThree4
import CondensedZenith.UpperThree5
import CondensedZenith.UpperThree6
import CondensedZenith.UpperThree7
import CondensedZenith.UpperThree8

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

theorem allThree {u : ℝ} (h : 1900/100000 ≤ u) (h' : u ≤ 4452/100000) : ThreeBand u := by
  rcases le_total u (2250/100000) with hl|h0
  · exact bandThree0 h hl
  rcases le_total u (2600/100000) with hl|h1
  · exact bandThree1 h0 hl
  rcases le_total u (2950/100000) with hl|h2
  · exact bandThree2 h1 hl
  rcases le_total u (3300/100000) with hl|h3
  · exact bandThree3 h2 hl
  rcases le_total u (3650/100000) with hl|h4
  · exact bandThree4 h3 hl
  rcases le_total u (4000/100000) with hl|h5
  · exact bandThree5 h4 hl
  rcases le_total u (4230/100000) with hl|h6
  · exact bandThree6 h5 hl
  rcases le_total u (4380/100000) with hl|h7
  · exact bandThree7 h6 hl
  exact bandThree8 h7 h'

end CondensedZenith.Cost
