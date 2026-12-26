import CondensedCrown.UpperSeven0
import CondensedCrown.UpperSeven1
import CondensedCrown.UpperSeven2

noncomputable section
namespace CondensedCrown.Cut
open CondensedApex.Roll (line slope3 base bonus)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000

theorem allSeven {w : ℝ} (h : 640000/10000000 ≤ w)
    (h' : w ≤ 1596000/10000000) : SevenBand w := by
  rcases le_total w (1300000/10000000) with hl|ha0
  · exact bandSeven0 h hl
  rcases le_total w (1490000/10000000) with hl|ha1
  · exact bandSeven1 ha0 hl
  exact bandSeven2 ha1 h'

end CondensedCrown.Cut
