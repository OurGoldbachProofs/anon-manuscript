import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 001110 in pair order 01,02,03,12,13,23. -/
theorem value001110 : orbit .blank .blank .arrow .arrow .arrow .blank = -126915515449712422784000 := by decide +kernel

theorem strict001110 : orbit .blank .blank .arrow .arrow .arrow .blank < 0 := by
  rw [value001110]
  decide

theorem strict011010 : orbit .blank .arrow .arrow .blank .arrow .blank < 0 :=
  move0 .blank .blank .arrow .arrow .arrow .blank strict001110

theorem strict001201 : orbit .blank .blank .arrow .back .blank .arrow < 0 :=
  move1 .blank .blank .arrow .arrow .arrow .blank strict001110

theorem strict010110 : orbit .blank .arrow .blank .arrow .arrow .blank < 0 :=
  move2 .blank .blank .arrow .arrow .arrow .blank strict001110

theorem strict101001 : orbit .arrow .blank .arrow .blank .blank .arrow < 0 :=
  move1 .blank .arrow .arrow .blank .arrow .blank strict011010

theorem strict011100 : orbit .blank .arrow .arrow .arrow .blank .blank < 0 :=
  move2 .blank .arrow .arrow .blank .arrow .blank strict011010

theorem strict020011 : orbit .blank .back .blank .blank .arrow .arrow < 0 :=
  move0 .blank .blank .arrow .back .blank .arrow strict001201

theorem strict010022 : orbit .blank .arrow .blank .blank .back .back < 0 :=
  move2 .blank .blank .arrow .back .blank .arrow strict001201

theorem strict100201 : orbit .arrow .blank .blank .back .blank .arrow < 0 :=
  move1 .blank .arrow .blank .arrow .arrow .blank strict010110

theorem strict200011 : orbit .back .blank .blank .blank .arrow .arrow < 0 :=
  move0 .arrow .blank .arrow .blank .blank .arrow strict101001

theorem strict110002 : orbit .arrow .arrow .blank .blank .blank .back < 0 :=
  move2 .arrow .blank .arrow .blank .blank .arrow strict101001

theorem strict101200 : orbit .arrow .blank .arrow .back .blank .blank < 0 :=
  move1 .blank .arrow .arrow .arrow .blank .blank strict011100

theorem strict002102 : orbit .blank .blank .back .arrow .blank .back < 0 :=
  move2 .blank .back .blank .blank .arrow .arrow strict020011

theorem strict100022 : orbit .arrow .blank .blank .blank .back .back < 0 :=
  move1 .blank .arrow .blank .blank .back .back strict010022

theorem strict220001 : orbit .back .back .blank .blank .blank .arrow < 0 :=
  move0 .arrow .blank .blank .back .blank .arrow strict100201

theorem strict200102 : orbit .back .blank .blank .arrow .blank .back < 0 :=
  move2 .back .blank .blank .blank .arrow .arrow strict200011

theorem strict110020 : orbit .arrow .arrow .blank .blank .back .blank < 0 :=
  move1 .arrow .arrow .blank .blank .blank .back strict110002

theorem strict220010 : orbit .back .back .blank .blank .arrow .blank < 0 :=
  move0 .arrow .blank .arrow .back .blank .blank strict101200

theorem strict002220 : orbit .blank .blank .back .back .back .blank < 0 :=
  move1 .blank .blank .back .arrow .blank .back strict002102

theorem strict202002 : orbit .back .blank .back .blank .blank .back < 0 :=
  move0 .arrow .blank .blank .blank .back .back strict100022

theorem strict020220 : orbit .blank .back .blank .back .back .blank < 0 :=
  move1 .back .blank .blank .arrow .blank .back strict200102

theorem strict202100 : orbit .back .blank .back .arrow .blank .blank < 0 :=
  move0 .arrow .arrow .blank .blank .back .blank strict110020

theorem strict022020 : orbit .blank .back .back .blank .back .blank < 0 :=
  move0 .blank .blank .back .back .back .blank strict002220

theorem strict022200 : orbit .blank .back .back .back .blank .blank < 0 :=
  move0 .blank .back .blank .back .back .blank strict020220

end Chc
