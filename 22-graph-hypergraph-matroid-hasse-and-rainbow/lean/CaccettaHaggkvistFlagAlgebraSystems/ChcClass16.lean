import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 002022 in pair order 01,02,03,12,13,23. -/
theorem value002022 : orbit .blank .blank .back .blank .back .back = -124010615816870784000 := by decide +kernel

theorem strict002022 : orbit .blank .blank .back .blank .back .back < 0 := by
  rw [value002022]
  decide

theorem strict020201 : orbit .blank .back .blank .back .blank .arrow < 0 :=
  move2 .blank .blank .back .blank .back .back strict002022

theorem strict200110 : orbit .back .blank .blank .arrow .arrow .blank < 0 :=
  move1 .blank .back .blank .back .blank .arrow strict020201

theorem strict111000 : orbit .arrow .arrow .arrow .blank .blank .blank < 0 :=
  move0 .back .blank .blank .arrow .arrow .blank strict200110

end Chc
