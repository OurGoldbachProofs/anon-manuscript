import CaccettaHaggkvistFlagAlgebraSystems.ChcFactorBlank
import CaccettaHaggkvistFlagAlgebraSystems.ChcFactorArrow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Four

theorem tangent_family {g u n : ℤ} (hn : 0 < n) (hd : u ^ 2 ≤ n * g) (a : ℤ) :
    0 ≤ g + 2 * a * u + a ^ 2 * n := by
  apply nonneg_of_mul_nonneg_right _ hn
  linarith only [hd,sq_nonneg (a * n + u)]

/-- The normalization is a common denominator for all six-coordinate
words. The SDP also allows every pair tangent, not just the chosen one. -/
theorem exact_sample : Feasible sample 138419 400000 norm := by
  refine ⟨by decide,normalize,full_support,exchange,equalities,induction_slacks,
    ?_,psdArrow,psdBlank⟩
  exact tangent_family arrow_mass determinant

theorem obstruction :
    ∃ w n, Feasible w 138419 400000 n ∧ (400000 : ℤ) < 3 * 138419 :=
  ⟨sample,norm,exact_sample,by decide⟩

theorem margin :
    (346048 : ℤ) * 400000 - 138419 * 1000000 = 200000 := by decide

end Four

end Chc
