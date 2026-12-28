import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 011120 in pair order 01,02,03,12,13,23. -/
theorem value011120 : orbit .blank .arrow .arrow .arrow .back .blank = -10304201673809295219712000 := by decide +kernel

theorem strict011120 : orbit .blank .arrow .arrow .arrow .back .blank < 0 := by
  rw [value011120]
  decide

theorem strict012110 : orbit .blank .arrow .back .arrow .arrow .blank < 0 :=
  move0 .blank .arrow .arrow .arrow .back .blank strict011120

theorem strict101202 : orbit .arrow .blank .arrow .back .blank .back < 0 :=
  move1 .blank .arrow .arrow .arrow .back .blank strict011120

theorem strict011210 : orbit .blank .arrow .arrow .back .arrow .blank < 0 :=
  move2 .blank .arrow .arrow .arrow .back .blank strict011120

theorem strict102201 : orbit .arrow .blank .back .back .blank .arrow < 0 :=
  move1 .blank .arrow .back .arrow .arrow .blank strict012110

theorem strict021110 : orbit .blank .back .arrow .arrow .arrow .blank < 0 :=
  move2 .blank .arrow .back .arrow .arrow .blank strict012110

theorem strict220012 : orbit .back .back .blank .blank .arrow .back < 0 :=
  move0 .arrow .blank .arrow .back .blank .back strict101202

theorem strict110021 : orbit .arrow .arrow .blank .blank .back .arrow < 0 :=
  move2 .arrow .blank .arrow .back .blank .back strict101202

theorem strict101101 : orbit .arrow .blank .arrow .arrow .blank .arrow < 0 :=
  move1 .blank .arrow .arrow .back .arrow .blank strict011210

theorem strict220021 : orbit .back .back .blank .blank .back .arrow < 0 :=
  move0 .arrow .blank .back .back .blank .arrow strict102201

theorem strict120022 : orbit .arrow .back .blank .blank .back .back < 0 :=
  move2 .arrow .blank .back .back .blank .arrow strict102201

theorem strict201201 : orbit .back .blank .arrow .back .blank .arrow < 0 :=
  move1 .blank .back .arrow .arrow .arrow .blank strict021110

theorem strict202101 : orbit .back .blank .back .arrow .blank .arrow < 0 :=
  move2 .back .back .blank .blank .arrow .back strict220012

theorem strict110012 : orbit .arrow .arrow .blank .blank .arrow .back < 0 :=
  move1 .arrow .arrow .blank .blank .back .arrow strict110021

theorem strict210011 : orbit .back .arrow .blank .blank .arrow .arrow < 0 :=
  move0 .arrow .blank .arrow .arrow .blank .arrow strict101101

theorem strict202202 : orbit .back .blank .back .back .blank .back < 0 :=
  move2 .back .back .blank .blank .back .arrow strict220021

theorem strict210022 : orbit .back .arrow .blank .blank .back .back < 0 :=
  move1 .arrow .back .blank .blank .back .back strict120022

theorem strict120011 : orbit .arrow .back .blank .blank .arrow .arrow < 0 :=
  move0 .back .blank .arrow .back .blank .arrow strict201201

theorem strict022210 : orbit .blank .back .back .back .arrow .blank < 0 :=
  move1 .back .blank .back .arrow .blank .arrow strict202101

theorem strict201102 : orbit .back .blank .arrow .arrow .blank .back < 0 :=
  move0 .arrow .arrow .blank .blank .arrow .back strict110012

theorem strict022120 : orbit .blank .back .back .arrow .back .blank < 0 :=
  move1 .back .blank .back .back .blank .back strict202202

theorem strict102102 : orbit .arrow .blank .back .arrow .blank .back < 0 :=
  move0 .back .arrow .blank .blank .back .back strict210022

theorem strict021220 : orbit .blank .back .arrow .back .back .blank < 0 :=
  move0 .blank .back .back .back .arrow .blank strict022210

theorem strict012220 : orbit .blank .arrow .back .back .back .blank < 0 :=
  move0 .blank .back .back .arrow .back .blank strict022120

end Chc
