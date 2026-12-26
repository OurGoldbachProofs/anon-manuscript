import OddPrimeSelmerLifting.AllK
import OddPrimeSelmerLifting.Curves
import OddPrimeSelmerLifting.Family
import OddPrimeSelmerLifting.Radical
import OddPrimeSelmerLifting.TwoTwists
import OddPrimeSelmerLifting.Witnesses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddPrimeSelmerLifting

/-- The zero target in the nonexceptional orientation. -/
theorem balanced_iff (a b : ℕ) : excess a b = 0 ↔ a ≤ 1 ∧ b ≤ 1 := by
  unfold excess
  omega

end OddPrimeSelmerLifting
