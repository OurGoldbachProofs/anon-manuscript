import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 001120 in pair order 01,02,03,12,13,23. -/
theorem value001120 : orbit .blank .blank .arrow .arrow .back .blank = -107025268814566784000 := by decide +kernel

theorem strict001120 : orbit .blank .blank .arrow .arrow .back .blank < 0 := by
  rw [value001120]
  decide

theorem strict012010 : orbit .blank .arrow .back .blank .arrow .blank < 0 :=
  move0 .blank .blank .arrow .arrow .back .blank strict001120

theorem strict001202 : orbit .blank .blank .arrow .back .blank .back < 0 :=
  move1 .blank .blank .arrow .arrow .back .blank strict001120

theorem strict010210 : orbit .blank .arrow .blank .back .arrow .blank < 0 :=
  move2 .blank .blank .arrow .arrow .back .blank strict001120

theorem strict102001 : orbit .arrow .blank .back .blank .blank .arrow < 0 :=
  move1 .blank .arrow .back .blank .arrow .blank strict012010

theorem strict021100 : orbit .blank .back .arrow .arrow .blank .blank < 0 :=
  move2 .blank .arrow .back .blank .arrow .blank strict012010

theorem strict020012 : orbit .blank .back .blank .blank .arrow .back < 0 :=
  move0 .blank .blank .arrow .back .blank .back strict001202

theorem strict010021 : orbit .blank .arrow .blank .blank .back .arrow < 0 :=
  move2 .blank .blank .arrow .back .blank .back strict001202

theorem strict100101 : orbit .arrow .blank .blank .arrow .blank .arrow < 0 :=
  move1 .blank .arrow .blank .back .arrow .blank strict010210

theorem strict200021 : orbit .back .blank .blank .blank .back .arrow < 0 :=
  move0 .arrow .blank .back .blank .blank .arrow strict102001

theorem strict120002 : orbit .arrow .back .blank .blank .blank .back < 0 :=
  move2 .arrow .blank .back .blank .blank .arrow strict102001

theorem strict201200 : orbit .back .blank .arrow .back .blank .blank < 0 :=
  move1 .blank .back .arrow .arrow .blank .blank strict021100

theorem strict002101 : orbit .blank .blank .back .arrow .blank .arrow < 0 :=
  move2 .blank .back .blank .blank .arrow .back strict020012

theorem strict100012 : orbit .arrow .blank .blank .blank .arrow .back < 0 :=
  move1 .blank .arrow .blank .blank .back .arrow strict010021

theorem strict210001 : orbit .back .arrow .blank .blank .blank .arrow < 0 :=
  move0 .arrow .blank .blank .arrow .blank .arrow strict100101

theorem strict200202 : orbit .back .blank .blank .back .blank .back < 0 :=
  move2 .back .blank .blank .blank .back .arrow strict200021

theorem strict210020 : orbit .back .arrow .blank .blank .back .blank < 0 :=
  move1 .arrow .back .blank .blank .blank .back strict120002

theorem strict120010 : orbit .arrow .back .blank .blank .arrow .blank < 0 :=
  move0 .back .blank .arrow .back .blank .blank strict201200

theorem strict002210 : orbit .blank .blank .back .back .arrow .blank < 0 :=
  move1 .blank .blank .back .arrow .blank .arrow strict002101

theorem strict201002 : orbit .back .blank .arrow .blank .blank .back < 0 :=
  move0 .arrow .blank .blank .blank .arrow .back strict100012

theorem strict020120 : orbit .blank .back .blank .arrow .back .blank < 0 :=
  move1 .back .blank .blank .back .blank .back strict200202

theorem strict102100 : orbit .arrow .blank .back .arrow .blank .blank < 0 :=
  move0 .back .arrow .blank .blank .back .blank strict210020

theorem strict021020 : orbit .blank .back .arrow .blank .back .blank < 0 :=
  move0 .blank .blank .back .back .arrow .blank strict002210

theorem strict012200 : orbit .blank .arrow .back .back .blank .blank < 0 :=
  move0 .blank .back .blank .arrow .back .blank strict020120

end Chc
