import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 001011 in pair order 01,02,03,12,13,23. -/
theorem value001011 : orbit .blank .blank .arrow .blank .arrow .arrow = -101601783835814784000 := by decide +kernel

theorem strict001011 : orbit .blank .blank .arrow .blank .arrow .arrow < 0 := by
  rw [value001011]
  decide

theorem strict010102 : orbit .blank .arrow .blank .arrow .blank .back < 0 :=
  move2 .blank .blank .arrow .blank .arrow .arrow strict001011

theorem strict100220 : orbit .arrow .blank .blank .back .back .blank < 0 :=
  move1 .blank .arrow .blank .arrow .blank .back strict010102

theorem strict222000 : orbit .back .back .back .blank .blank .blank < 0 :=
  move0 .arrow .blank .blank .back .back .blank strict100220

end Chc
