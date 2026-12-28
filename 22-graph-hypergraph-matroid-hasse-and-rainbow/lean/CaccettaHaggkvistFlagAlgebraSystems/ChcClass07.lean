import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 001012 in pair order 01,02,03,12,13,23. -/
theorem value001012 : orbit .blank .blank .arrow .blank .arrow .back = -106210590598310784000 := by decide +kernel

theorem strict001012 : orbit .blank .blank .arrow .blank .arrow .back < 0 := by
  rw [value001012]
  decide

theorem strict001021 : orbit .blank .blank .arrow .blank .back .arrow < 0 :=
  move1 .blank .blank .arrow .blank .arrow .back strict001012

theorem strict010101 : orbit .blank .arrow .blank .arrow .blank .arrow < 0 :=
  move2 .blank .blank .arrow .blank .arrow .back strict001012

theorem strict002011 : orbit .blank .blank .back .blank .arrow .arrow < 0 :=
  move0 .blank .blank .arrow .blank .back .arrow strict001021

theorem strict010202 : orbit .blank .arrow .blank .back .blank .back < 0 :=
  move2 .blank .blank .arrow .blank .back .arrow strict001021

theorem strict100210 : orbit .arrow .blank .blank .back .arrow .blank < 0 :=
  move1 .blank .arrow .blank .arrow .blank .arrow strict010101

theorem strict020102 : orbit .blank .back .blank .arrow .blank .back < 0 :=
  move2 .blank .blank .back .blank .arrow .arrow strict002011

theorem strict100120 : orbit .arrow .blank .blank .arrow .back .blank < 0 :=
  move1 .blank .arrow .blank .back .blank .back strict010202

theorem strict221000 : orbit .back .back .arrow .blank .blank .blank < 0 :=
  move0 .arrow .blank .blank .back .arrow .blank strict100210

theorem strict200220 : orbit .back .blank .blank .back .back .blank < 0 :=
  move1 .blank .back .blank .arrow .blank .back strict020102

theorem strict212000 : orbit .back .arrow .back .blank .blank .blank < 0 :=
  move0 .arrow .blank .blank .arrow .back .blank strict100120

theorem strict122000 : orbit .arrow .back .back .blank .blank .blank < 0 :=
  move0 .back .blank .blank .back .back .blank strict200220

end Chc
