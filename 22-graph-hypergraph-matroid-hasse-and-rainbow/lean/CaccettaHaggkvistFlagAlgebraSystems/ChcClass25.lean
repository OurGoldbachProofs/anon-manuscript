import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 011220 in pair order 01,02,03,12,13,23. -/
theorem value011220 : orbit .blank .arrow .arrow .back .back .blank = -101222550295219712000 := by decide +kernel

theorem strict011220 : orbit .blank .arrow .arrow .back .back .blank < 0 := by
  rw [value011220]
  decide

theorem strict022110 : orbit .blank .back .back .arrow .arrow .blank < 0 :=
  move0 .blank .arrow .arrow .back .back .blank strict011220

theorem strict101102 : orbit .arrow .blank .arrow .arrow .blank .back < 0 :=
  move1 .blank .arrow .arrow .back .back .blank strict011220

theorem strict202201 : orbit .back .blank .back .back .blank .arrow < 0 :=
  move1 .blank .back .back .arrow .arrow .blank strict022110

theorem strict210012 : orbit .back .arrow .blank .blank .arrow .back < 0 :=
  move0 .arrow .blank .arrow .arrow .blank .back strict101102

theorem strict110011 : orbit .arrow .arrow .blank .blank .arrow .arrow < 0 :=
  move2 .arrow .blank .arrow .arrow .blank .back strict101102

theorem strict120021 : orbit .arrow .back .blank .blank .back .arrow < 0 :=
  move0 .back .blank .back .back .blank .arrow strict202201

theorem strict220022 : orbit .back .back .blank .blank .back .back < 0 :=
  move2 .back .blank .back .back .blank .arrow strict202201

theorem strict201101 : orbit .back .blank .arrow .arrow .blank .arrow < 0 :=
  move2 .back .arrow .blank .blank .arrow .back strict210012

theorem strict102202 : orbit .arrow .blank .back .back .blank .back < 0 :=
  move2 .arrow .back .blank .blank .back .arrow strict120021

theorem strict021210 : orbit .blank .back .arrow .back .arrow .blank < 0 :=
  move1 .back .blank .arrow .arrow .blank .arrow strict201101

theorem strict012120 : orbit .blank .arrow .back .arrow .back .blank < 0 :=
  move1 .arrow .blank .back .back .blank .back strict102202

end Chc
