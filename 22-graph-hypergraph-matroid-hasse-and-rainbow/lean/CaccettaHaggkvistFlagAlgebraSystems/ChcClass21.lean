import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 011110 in pair order 01,02,03,12,13,23. -/
theorem value011110 : orbit .blank .arrow .arrow .arrow .arrow .blank = -113345456193075712000 := by decide +kernel

theorem strict011110 : orbit .blank .arrow .arrow .arrow .arrow .blank < 0 := by
  rw [value011110]
  decide

theorem strict101201 : orbit .arrow .blank .arrow .back .blank .arrow < 0 :=
  move1 .blank .arrow .arrow .arrow .arrow .blank strict011110

theorem strict220011 : orbit .back .back .blank .blank .arrow .arrow < 0 :=
  move0 .arrow .blank .arrow .back .blank .arrow strict101201

theorem strict110022 : orbit .arrow .arrow .blank .blank .back .back < 0 :=
  move2 .arrow .blank .arrow .back .blank .arrow strict101201

theorem strict202102 : orbit .back .blank .back .arrow .blank .back < 0 :=
  move2 .back .back .blank .blank .arrow .arrow strict220011

theorem strict022220 : orbit .blank .back .back .back .back .blank < 0 :=
  move1 .back .blank .back .arrow .blank .back strict202102

end Chc
