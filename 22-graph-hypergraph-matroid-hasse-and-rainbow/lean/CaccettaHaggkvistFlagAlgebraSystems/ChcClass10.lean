import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 001101 in pair order 01,02,03,12,13,23. -/
theorem value001101 : orbit .blank .blank .arrow .arrow .blank .arrow = -99761945433318784000 := by decide +kernel

theorem strict001101 : orbit .blank .blank .arrow .arrow .blank .arrow < 0 := by
  rw [value001101]
  decide

theorem strict010011 : orbit .blank .arrow .blank .blank .arrow .arrow < 0 :=
  move0 .blank .blank .arrow .arrow .blank .arrow strict001101

theorem strict001210 : orbit .blank .blank .arrow .back .arrow .blank < 0 :=
  move1 .blank .blank .arrow .arrow .blank .arrow strict001101

theorem strict010012 : orbit .blank .arrow .blank .blank .arrow .back < 0 :=
  move2 .blank .blank .arrow .arrow .blank .arrow strict001101

theorem strict100011 : orbit .arrow .blank .blank .blank .arrow .arrow < 0 :=
  move1 .blank .arrow .blank .blank .arrow .arrow strict010011

theorem strict001102 : orbit .blank .blank .arrow .arrow .blank .back < 0 :=
  move2 .blank .arrow .blank .blank .arrow .arrow strict010011

theorem strict021010 : orbit .blank .back .arrow .blank .arrow .blank < 0 :=
  move0 .blank .blank .arrow .back .arrow .blank strict001210

theorem strict010120 : orbit .blank .arrow .blank .arrow .back .blank < 0 :=
  move2 .blank .blank .arrow .back .arrow .blank strict001210

theorem strict100021 : orbit .arrow .blank .blank .blank .back .arrow < 0 :=
  move1 .blank .arrow .blank .blank .arrow .back strict010012

theorem strict201001 : orbit .back .blank .arrow .blank .blank .arrow < 0 :=
  move0 .arrow .blank .blank .blank .arrow .arrow strict100011

theorem strict100102 : orbit .arrow .blank .blank .arrow .blank .back < 0 :=
  move2 .arrow .blank .blank .blank .arrow .arrow strict100011

theorem strict001220 : orbit .blank .blank .arrow .back .back .blank < 0 :=
  move1 .blank .blank .arrow .arrow .blank .back strict001102

theorem strict012100 : orbit .blank .arrow .back .arrow .blank .blank < 0 :=
  move2 .blank .back .arrow .blank .arrow .blank strict021010

theorem strict100202 : orbit .arrow .blank .blank .back .blank .back < 0 :=
  move1 .blank .arrow .blank .arrow .back .blank strict010120

theorem strict202001 : orbit .back .blank .back .blank .blank .arrow < 0 :=
  move0 .arrow .blank .blank .blank .back .arrow strict100021

theorem strict210002 : orbit .back .arrow .blank .blank .blank .back < 0 :=
  move2 .back .blank .arrow .blank .blank .arrow strict201001

theorem strict010220 : orbit .blank .arrow .blank .back .back .blank < 0 :=
  move1 .arrow .blank .blank .arrow .blank .back strict100102

theorem strict022010 : orbit .blank .back .back .blank .arrow .blank < 0 :=
  move0 .blank .blank .arrow .back .back .blank strict001220

theorem strict102200 : orbit .arrow .blank .back .back .blank .blank < 0 :=
  move1 .blank .arrow .back .arrow .blank .blank strict012100

theorem strict220002 : orbit .back .back .blank .blank .blank .back < 0 :=
  move0 .arrow .blank .blank .back .blank .back strict100202

theorem strict120020 : orbit .arrow .back .blank .blank .back .blank < 0 :=
  move1 .back .arrow .blank .blank .blank .back strict210002

theorem strict022100 : orbit .blank .back .back .arrow .blank .blank < 0 :=
  move0 .blank .arrow .blank .back .back .blank strict010220

theorem strict220020 : orbit .back .back .blank .blank .back .blank < 0 :=
  move0 .arrow .blank .back .back .blank .blank strict102200

theorem strict202200 : orbit .back .blank .back .back .blank .blank < 0 :=
  move0 .arrow .back .blank .blank .back .blank strict120020

end Chc
