import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 000001 in pair order 01,02,03,12,13,23. -/
theorem value000001 : orbit .blank .blank .blank .blank .blank .arrow = -34835777374978956928000 := by decide +kernel

theorem strict000001 : orbit .blank .blank .blank .blank .blank .arrow < 0 := by
  rw [value000001]
  decide

theorem strict000010 : orbit .blank .blank .blank .blank .arrow .blank < 0 :=
  move1 .blank .blank .blank .blank .blank .arrow strict000001

theorem strict000002 : orbit .blank .blank .blank .blank .blank .back < 0 :=
  move2 .blank .blank .blank .blank .blank .arrow strict000001

theorem strict001000 : orbit .blank .blank .arrow .blank .blank .blank < 0 :=
  move0 .blank .blank .blank .blank .arrow .blank strict000010

theorem strict000100 : orbit .blank .blank .blank .arrow .blank .blank < 0 :=
  move2 .blank .blank .blank .blank .arrow .blank strict000010

theorem strict000020 : orbit .blank .blank .blank .blank .back .blank < 0 :=
  move1 .blank .blank .blank .blank .blank .back strict000002

theorem strict010000 : orbit .blank .arrow .blank .blank .blank .blank < 0 :=
  move2 .blank .blank .arrow .blank .blank .blank strict001000

theorem strict000200 : orbit .blank .blank .blank .back .blank .blank < 0 :=
  move1 .blank .blank .blank .arrow .blank .blank strict000100

theorem strict002000 : orbit .blank .blank .back .blank .blank .blank < 0 :=
  move0 .blank .blank .blank .blank .back .blank strict000020

theorem strict100000 : orbit .arrow .blank .blank .blank .blank .blank < 0 :=
  move1 .blank .arrow .blank .blank .blank .blank strict010000

theorem strict020000 : orbit .blank .back .blank .blank .blank .blank < 0 :=
  move0 .blank .blank .blank .back .blank .blank strict000200

theorem strict200000 : orbit .back .blank .blank .blank .blank .blank < 0 :=
  move0 .arrow .blank .blank .blank .blank .blank strict100000

end Chc
