import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 000012 in pair order 01,02,03,12,13,23. -/
theorem value000012 : orbit .blank .blank .blank .blank .arrow .back = -112399758396761856000 := by decide +kernel

theorem strict000012 : orbit .blank .blank .blank .blank .arrow .back < 0 := by
  rw [value000012]
  decide

theorem strict001002 : orbit .blank .blank .arrow .blank .blank .back < 0 :=
  move0 .blank .blank .blank .blank .arrow .back strict000012

theorem strict000021 : orbit .blank .blank .blank .blank .back .arrow < 0 :=
  move1 .blank .blank .blank .blank .arrow .back strict000012

theorem strict000101 : orbit .blank .blank .blank .arrow .blank .arrow < 0 :=
  move2 .blank .blank .blank .blank .arrow .back strict000012

theorem strict001020 : orbit .blank .blank .arrow .blank .back .blank < 0 :=
  move1 .blank .blank .arrow .blank .blank .back strict001002

theorem strict010001 : orbit .blank .arrow .blank .blank .blank .arrow < 0 :=
  move2 .blank .blank .arrow .blank .blank .back strict001002

theorem strict002001 : orbit .blank .blank .back .blank .blank .arrow < 0 :=
  move0 .blank .blank .blank .blank .back .arrow strict000021

theorem strict000202 : orbit .blank .blank .blank .back .blank .back < 0 :=
  move2 .blank .blank .blank .blank .back .arrow strict000021

theorem strict000210 : orbit .blank .blank .blank .back .arrow .blank < 0 :=
  move1 .blank .blank .blank .arrow .blank .arrow strict000101

theorem strict002010 : orbit .blank .blank .back .blank .arrow .blank < 0 :=
  move0 .blank .blank .arrow .blank .back .blank strict001020

theorem strict010200 : orbit .blank .arrow .blank .back .blank .blank < 0 :=
  move2 .blank .blank .arrow .blank .back .blank strict001020

theorem strict100010 : orbit .arrow .blank .blank .blank .arrow .blank < 0 :=
  move1 .blank .arrow .blank .blank .blank .arrow strict010001

theorem strict020002 : orbit .blank .back .blank .blank .blank .back < 0 :=
  move2 .blank .blank .back .blank .blank .arrow strict002001

theorem strict000120 : orbit .blank .blank .blank .arrow .back .blank < 0 :=
  move1 .blank .blank .blank .back .blank .back strict000202

theorem strict021000 : orbit .blank .back .arrow .blank .blank .blank < 0 :=
  move0 .blank .blank .blank .back .arrow .blank strict000210

theorem strict020100 : orbit .blank .back .blank .arrow .blank .blank < 0 :=
  move2 .blank .blank .back .blank .arrow .blank strict002010

theorem strict100100 : orbit .arrow .blank .blank .arrow .blank .blank < 0 :=
  move1 .blank .arrow .blank .back .blank .blank strict010200

theorem strict201000 : orbit .back .blank .arrow .blank .blank .blank < 0 :=
  move0 .arrow .blank .blank .blank .arrow .blank strict100010

theorem strict200020 : orbit .back .blank .blank .blank .back .blank < 0 :=
  move1 .blank .back .blank .blank .blank .back strict020002

theorem strict012000 : orbit .blank .arrow .back .blank .blank .blank < 0 :=
  move0 .blank .blank .blank .arrow .back .blank strict000120

theorem strict200200 : orbit .back .blank .blank .back .blank .blank < 0 :=
  move1 .blank .back .blank .arrow .blank .blank strict020100

theorem strict210000 : orbit .back .arrow .blank .blank .blank .blank < 0 :=
  move0 .arrow .blank .blank .arrow .blank .blank strict100100

theorem strict102000 : orbit .arrow .blank .back .blank .blank .blank < 0 :=
  move0 .back .blank .blank .blank .back .blank strict200020

theorem strict120000 : orbit .arrow .back .blank .blank .blank .blank < 0 :=
  move0 .back .blank .blank .back .blank .blank strict200200

end Chc
