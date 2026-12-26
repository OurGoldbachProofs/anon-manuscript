import CondensedZenith.UpperSeven0
import CondensedZenith.UpperSeven1

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

theorem allSeven {u : ℝ} (h : 6400/100000 ≤ u) (h' : u ≤ 13300/100000) : SevenBand u := by
  rcases le_total u (10400/100000) with hl|h0
  · exact bandSeven0 h hl
  exact bandSeven1 h0 h'

end CondensedZenith.Cost
