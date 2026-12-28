import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 000011 in pair order 01,02,03,12,13,23. -/
theorem value000011 : orbit .blank .blank .blank .blank .arrow .arrow = -106317162015513856000 := by decide +kernel

theorem strict000011 : orbit .blank .blank .blank .blank .arrow .arrow < 0 := by
  rw [value000011]
  decide

theorem strict001001 : orbit .blank .blank .arrow .blank .blank .arrow < 0 :=
  move0 .blank .blank .blank .blank .arrow .arrow strict000011

theorem strict000102 : orbit .blank .blank .blank .arrow .blank .back < 0 :=
  move2 .blank .blank .blank .blank .arrow .arrow strict000011

theorem strict001010 : orbit .blank .blank .arrow .blank .arrow .blank < 0 :=
  move1 .blank .blank .arrow .blank .blank .arrow strict001001

theorem strict010002 : orbit .blank .arrow .blank .blank .blank .back < 0 :=
  move2 .blank .blank .arrow .blank .blank .arrow strict001001

theorem strict000220 : orbit .blank .blank .blank .back .back .blank < 0 :=
  move1 .blank .blank .blank .arrow .blank .back strict000102

theorem strict010100 : orbit .blank .arrow .blank .arrow .blank .blank < 0 :=
  move2 .blank .blank .arrow .blank .arrow .blank strict001010

theorem strict100020 : orbit .arrow .blank .blank .blank .back .blank < 0 :=
  move1 .blank .arrow .blank .blank .blank .back strict010002

theorem strict022000 : orbit .blank .back .back .blank .blank .blank < 0 :=
  move0 .blank .blank .blank .back .back .blank strict000220

theorem strict100200 : orbit .arrow .blank .blank .back .blank .blank < 0 :=
  move1 .blank .arrow .blank .arrow .blank .blank strict010100

theorem strict202000 : orbit .back .blank .back .blank .blank .blank < 0 :=
  move0 .arrow .blank .blank .blank .back .blank strict100020

theorem strict220000 : orbit .back .back .blank .blank .blank .blank < 0 :=
  move0 .arrow .blank .blank .back .blank .blank strict100200

end Chc
