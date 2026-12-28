import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 012210 in pair order 01,02,03,12,13,23. -/
theorem value012210 : orbit .blank .arrow .back .back .arrow .blank = -105236608397363712000 := by decide +kernel

theorem strict012210 : orbit .blank .arrow .back .back .arrow .blank < 0 := by
  rw [value012210]
  decide

theorem strict021120 : orbit .blank .back .arrow .arrow .back .blank < 0 :=
  move0 .blank .arrow .back .back .arrow .blank strict012210

theorem strict102101 : orbit .arrow .blank .back .arrow .blank .arrow < 0 :=
  move1 .blank .arrow .back .back .arrow .blank strict012210

theorem strict201202 : orbit .back .blank .arrow .back .blank .back < 0 :=
  move1 .blank .back .arrow .arrow .back .blank strict021120

theorem strict210021 : orbit .back .arrow .blank .blank .back .arrow < 0 :=
  move0 .arrow .blank .back .arrow .blank .arrow strict102101

theorem strict120012 : orbit .arrow .back .blank .blank .arrow .back < 0 :=
  move2 .arrow .blank .back .arrow .blank .arrow strict102101

end Chc
