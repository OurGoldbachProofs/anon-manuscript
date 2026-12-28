import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 000000 in pair order 01,02,03,12,13,23. -/
theorem value000000 : orbit .blank .blank .blank .blank .blank .blank = -114205302726144000000 := by decide +kernel

theorem strict000000 : orbit .blank .blank .blank .blank .blank .blank < 0 := by
  rw [value000000]
  decide

end Chc
