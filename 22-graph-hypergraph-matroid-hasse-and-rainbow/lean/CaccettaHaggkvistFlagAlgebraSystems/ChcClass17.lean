import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 002110 in pair order 01,02,03,12,13,23. -/
theorem value002110 : orbit .blank .blank .back .arrow .arrow .blank = -10131653517820093670784000 := by decide +kernel

theorem strict002110 : orbit .blank .blank .back .arrow .arrow .blank < 0 := by
  rw [value002110]
  decide

theorem strict011020 : orbit .blank .arrow .arrow .blank .back .blank < 0 :=
  move0 .blank .blank .back .arrow .arrow .blank strict002110

theorem strict002201 : orbit .blank .blank .back .back .blank .arrow < 0 :=
  move1 .blank .blank .back .arrow .arrow .blank strict002110

theorem strict020110 : orbit .blank .back .blank .arrow .arrow .blank < 0 :=
  move2 .blank .blank .back .arrow .arrow .blank strict002110

theorem strict101002 : orbit .arrow .blank .arrow .blank .blank .back < 0 :=
  move1 .blank .arrow .arrow .blank .back .blank strict011020

theorem strict011200 : orbit .blank .arrow .arrow .back .blank .blank < 0 :=
  move2 .blank .arrow .arrow .blank .back .blank strict011020

theorem strict020021 : orbit .blank .back .blank .blank .back .arrow < 0 :=
  move0 .blank .blank .back .back .blank .arrow strict002201

theorem strict020022 : orbit .blank .back .blank .blank .back .back < 0 :=
  move2 .blank .blank .back .back .blank .arrow strict002201

theorem strict200201 : orbit .back .blank .blank .back .blank .arrow < 0 :=
  move1 .blank .back .blank .arrow .arrow .blank strict020110

theorem strict200012 : orbit .back .blank .blank .blank .arrow .back < 0 :=
  move0 .arrow .blank .arrow .blank .blank .back strict101002

theorem strict110001 : orbit .arrow .arrow .blank .blank .blank .arrow < 0 :=
  move2 .arrow .blank .arrow .blank .blank .back strict101002

theorem strict101100 : orbit .arrow .blank .arrow .arrow .blank .blank < 0 :=
  move1 .blank .arrow .arrow .back .blank .blank strict011200

theorem strict002202 : orbit .blank .blank .back .back .blank .back < 0 :=
  move2 .blank .back .blank .blank .back .arrow strict020021

theorem strict200022 : orbit .back .blank .blank .blank .back .back < 0 :=
  move1 .blank .back .blank .blank .back .back strict020022

theorem strict120001 : orbit .arrow .back .blank .blank .blank .arrow < 0 :=
  move0 .back .blank .blank .back .blank .arrow strict200201

theorem strict200101 : orbit .back .blank .blank .arrow .blank .arrow < 0 :=
  move2 .back .blank .blank .blank .arrow .back strict200012

theorem strict110010 : orbit .arrow .arrow .blank .blank .arrow .blank < 0 :=
  move1 .arrow .arrow .blank .blank .blank .arrow strict110001

theorem strict210010 : orbit .back .arrow .blank .blank .arrow .blank < 0 :=
  move0 .arrow .blank .arrow .arrow .blank .blank strict101100

theorem strict002120 : orbit .blank .blank .back .arrow .back .blank < 0 :=
  move1 .blank .blank .back .back .blank .back strict002202

theorem strict102002 : orbit .arrow .blank .back .blank .blank .back < 0 :=
  move0 .back .blank .blank .blank .back .back strict200022

theorem strict020210 : orbit .blank .back .blank .back .arrow .blank < 0 :=
  move1 .back .blank .blank .arrow .blank .arrow strict200101

theorem strict201100 : orbit .back .blank .arrow .arrow .blank .blank < 0 :=
  move0 .arrow .arrow .blank .blank .arrow .blank strict110010

theorem strict012020 : orbit .blank .arrow .back .blank .back .blank < 0 :=
  move0 .blank .blank .back .arrow .back .blank strict002120

theorem strict021200 : orbit .blank .back .arrow .back .blank .blank < 0 :=
  move0 .blank .back .blank .back .arrow .blank strict020210

end Chc
