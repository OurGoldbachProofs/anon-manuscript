import CondensedDeepExt.PriceMixtureWalshEight
import CondensedDeepExt.PriceMixtureWalshSixteen
import CondensedDeepExt.PriceMixturePaley
import CondensedDeepExt.PriceMixtureSignZero
import CondensedDeepExt.PriceMixtureSignOne
import CondensedDeepExt.PriceMixtureSignFour

namespace CondensedDeepExt.Mixture

/-- With the prescribed linear weights, all six signs have decompositions
whose cubed price is strictly below 1.028 times the coordinate budget. -/
theorem six_bounds :
    Certificate 8 walsh ∧ Certificate 16 walsh ∧ Certificate 12 paley ∧
    Certificate 8 signZero ∧ Certificate 8 signOne ∧ Certificate 8 signFour :=
  ⟨walshEight_bound, walshSixteen_bound, paley_bound,
    signZero_bound, signOne_bound, signFour_bound⟩

end CondensedDeepExt.Mixture
