import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSeparation
import CaccettaHaggkvistFlagAlgebraSystems.ChcFourSeparation
import CaccettaHaggkvistFlagAlgebraSystems.ChcIndHompe
import CaccettaHaggkvistFlagAlgebraSystems.ChcIndTight
import CaccettaHaggkvistFlagAlgebraSystems.ChcReductions
import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpLimits
import CaccettaHaggkvistFlagAlgebraSystems.ChcTransCayley

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- A short simple cycle, including the digon alternative. -/
theorem finite_cycle {V : Type} [Fintype V] [Nonempty V] (D : Digraph V)
    (h : 68487 * Fintype.card V < 200000 * delta D.arc + 68487) :
    ∃ k ≤ 3, Cycle D.arc k :=
  (digraph_short h).cycle

end Chc
