import AbelianArtinAllG.AffineRows
import AbelianArtinAllG.AnalyticInputs
import AbelianArtinAllG.CriticalWindow
import AbelianArtinAllG.CubicQuotientMap
import AbelianArtinAllG.DiagonalEstimates
import AbelianArtinAllG.DimensionBalance
import AbelianArtinAllG.EndomorphismRanks
import AbelianArtinAllG.FrobeniusCounts
import AbelianArtinAllG.GreedyEvaluation
import AbelianArtinAllG.IsogenyTransport
import AbelianArtinAllG.JetFiltration
import AbelianArtinAllG.MomentObstructions
import AbelianArtinAllG.SieveBookkeeping
import AbelianArtinAllG.SurvivorRecursion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG

/-- Normalized large-prime charges after the finite sieve. -/
theorem fourteen {good allBad discarded success : ℚ}
    (sieved : 189846/1000000 ≤ good) (large : allBad ≤ 188/1000)
    (tail : discarded ≤ 14/20000)
    (cover : good ≤ allBad + discarded + success) :
    1146/1000000 ≤ success := by
  linarith

/-- The two large-layer estimates at the common optimized cutoff. -/
theorem optimum {g r : ℚ} (hg : 0 < g) (hr : 0 < r) (rank : DimensionBalance.cost g < r) :
    let z := DimensionBalance.cut g r
    1/2+2*g*z = (g-z)*(1/g+2/r) ∧ 1/2+2*g*z < 1 := by
  dsimp only
  rw [DimensionBalance.line_balance hg hr, DimensionBalance.height_balance hg hr]
  exact ⟨rfl, sub_lt_self _ ((DimensionBalance.strict hg hr).mpr rank)⟩

theorem transported_margin {d c : ℚ} (hd : 22236/100000 < d) (hc : c < 183/1000) :
    3936/100000 < d - c := by linarith

end AbelianArtinAllG

#print axioms AbelianArtinAllG.fourteen
#print axioms AbelianArtinAllG.optimum
#print axioms AbelianArtinAllG.transported_margin
