import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 001022 in pair order 01,02,03,12,13,23. -/
theorem value001022 : orbit .blank .blank .arrow .blank .back .back = -107801177258662784000 := by decide +kernel

theorem strict001022 : orbit .blank .blank .arrow .blank .back .back < 0 := by
  rw [value001022]
  decide

theorem strict002012 : orbit .blank .blank .back .blank .arrow .back < 0 :=
  move0 .blank .blank .arrow .blank .back .back strict001022

theorem strict010201 : orbit .blank .arrow .blank .back .blank .arrow < 0 :=
  move2 .blank .blank .arrow .blank .back .back strict001022

theorem strict002021 : orbit .blank .blank .back .blank .back .arrow < 0 :=
  move1 .blank .blank .back .blank .arrow .back strict002012

theorem strict020101 : orbit .blank .back .blank .arrow .blank .arrow < 0 :=
  move2 .blank .blank .back .blank .arrow .back strict002012

theorem strict100110 : orbit .arrow .blank .blank .arrow .arrow .blank < 0 :=
  move1 .blank .arrow .blank .back .blank .arrow strict010201

theorem strict020202 : orbit .blank .back .blank .back .blank .back < 0 :=
  move2 .blank .blank .back .blank .back .arrow strict002021

theorem strict200210 : orbit .back .blank .blank .back .arrow .blank < 0 :=
  move1 .blank .back .blank .arrow .blank .arrow strict020101

theorem strict211000 : orbit .back .arrow .arrow .blank .blank .blank < 0 :=
  move0 .arrow .blank .blank .arrow .arrow .blank strict100110

theorem strict200120 : orbit .back .blank .blank .arrow .back .blank < 0 :=
  move1 .blank .back .blank .back .blank .back strict020202

theorem strict121000 : orbit .arrow .back .arrow .blank .blank .blank < 0 :=
  move0 .back .blank .blank .back .arrow .blank strict200210

theorem strict112000 : orbit .arrow .arrow .back .blank .blank .blank < 0 :=
  move0 .back .blank .blank .arrow .back .blank strict200120

end Chc
