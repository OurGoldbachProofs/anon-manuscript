import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 001100 in pair order 01,02,03,12,13,23. -/
theorem value001100 : orbit .blank .blank .arrow .arrow .blank .blank = -100915659231769856000 := by decide +kernel

theorem strict001100 : orbit .blank .blank .arrow .arrow .blank .blank < 0 := by
  rw [value001100]
  decide

theorem strict010010 : orbit .blank .arrow .blank .blank .arrow .blank < 0 :=
  move0 .blank .blank .arrow .arrow .blank .blank strict001100

theorem strict001200 : orbit .blank .blank .arrow .back .blank .blank < 0 :=
  move1 .blank .blank .arrow .arrow .blank .blank strict001100

theorem strict100001 : orbit .arrow .blank .blank .blank .blank .arrow < 0 :=
  move1 .blank .arrow .blank .blank .arrow .blank strict010010

theorem strict020010 : orbit .blank .back .blank .blank .arrow .blank < 0 :=
  move0 .blank .blank .arrow .back .blank .blank strict001200

theorem strict010020 : orbit .blank .arrow .blank .blank .back .blank < 0 :=
  move2 .blank .blank .arrow .back .blank .blank strict001200

theorem strict200001 : orbit .back .blank .blank .blank .blank .arrow < 0 :=
  move0 .arrow .blank .blank .blank .blank .arrow strict100001

theorem strict100002 : orbit .arrow .blank .blank .blank .blank .back < 0 :=
  move2 .arrow .blank .blank .blank .blank .arrow strict100001

theorem strict002100 : orbit .blank .blank .back .arrow .blank .blank < 0 :=
  move2 .blank .back .blank .blank .arrow .blank strict020010

theorem strict200002 : orbit .back .blank .blank .blank .blank .back < 0 :=
  move2 .back .blank .blank .blank .blank .arrow strict200001

theorem strict002200 : orbit .blank .blank .back .back .blank .blank < 0 :=
  move1 .blank .blank .back .arrow .blank .blank strict002100

theorem strict020020 : orbit .blank .back .blank .blank .back .blank < 0 :=
  move1 .back .blank .blank .blank .blank .back strict200002

end Chc
