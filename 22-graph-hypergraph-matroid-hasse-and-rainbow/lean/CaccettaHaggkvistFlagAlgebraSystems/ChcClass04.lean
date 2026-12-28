import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 000022 in pair order 01,02,03,12,13,23. -/
theorem value000022 : orbit .blank .blank .blank .blank .back .back = -117685758675865856000 := by decide +kernel

theorem strict000022 : orbit .blank .blank .blank .blank .back .back < 0 := by
  rw [value000022]
  decide

theorem strict002002 : orbit .blank .blank .back .blank .blank .back < 0 :=
  move0 .blank .blank .blank .blank .back .back strict000022

theorem strict000201 : orbit .blank .blank .blank .back .blank .arrow < 0 :=
  move2 .blank .blank .blank .blank .back .back strict000022

theorem strict002020 : orbit .blank .blank .back .blank .back .blank < 0 :=
  move1 .blank .blank .back .blank .blank .back strict002002

theorem strict020001 : orbit .blank .back .blank .blank .blank .arrow < 0 :=
  move2 .blank .blank .back .blank .blank .back strict002002

theorem strict000110 : orbit .blank .blank .blank .arrow .arrow .blank < 0 :=
  move1 .blank .blank .blank .back .blank .arrow strict000201

theorem strict020200 : orbit .blank .back .blank .back .blank .blank < 0 :=
  move2 .blank .blank .back .blank .back .blank strict002020

theorem strict200010 : orbit .back .blank .blank .blank .arrow .blank < 0 :=
  move1 .blank .back .blank .blank .blank .arrow strict020001

theorem strict011000 : orbit .blank .arrow .arrow .blank .blank .blank < 0 :=
  move0 .blank .blank .blank .arrow .arrow .blank strict000110

theorem strict200100 : orbit .back .blank .blank .arrow .blank .blank < 0 :=
  move1 .blank .back .blank .back .blank .blank strict020200

theorem strict101000 : orbit .arrow .blank .arrow .blank .blank .blank < 0 :=
  move0 .back .blank .blank .blank .arrow .blank strict200010

theorem strict110000 : orbit .arrow .arrow .blank .blank .blank .blank < 0 :=
  move0 .back .blank .blank .arrow .blank .blank strict200100

end Chc
