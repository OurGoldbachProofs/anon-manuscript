import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 002112 in pair order 01,02,03,12,13,23. -/
theorem value002112 : orbit .blank .blank .back .arrow .arrow .back = -24782132636959881587712000 := by decide +kernel

theorem strict002112 : orbit .blank .blank .back .arrow .arrow .back < 0 := by
  rw [value002112]
  decide

theorem strict011022 : orbit .blank .arrow .arrow .blank .back .back < 0 :=
  move0 .blank .blank .back .arrow .arrow .back strict002112

theorem strict002221 : orbit .blank .blank .back .back .back .arrow < 0 :=
  move1 .blank .blank .back .arrow .arrow .back strict002112

theorem strict020111 : orbit .blank .back .blank .arrow .arrow .arrow < 0 :=
  move2 .blank .blank .back .arrow .arrow .back strict002112

theorem strict101022 : orbit .arrow .blank .arrow .blank .back .back < 0 :=
  move1 .blank .arrow .arrow .blank .back .back strict011022

theorem strict011201 : orbit .blank .arrow .arrow .back .blank .arrow < 0 :=
  move2 .blank .arrow .arrow .blank .back .back strict011022

theorem strict022021 : orbit .blank .back .back .blank .back .arrow < 0 :=
  move0 .blank .blank .back .back .back .arrow strict002221

theorem strict020222 : orbit .blank .back .blank .back .back .back < 0 :=
  move2 .blank .blank .back .back .back .arrow strict002221

theorem strict200211 : orbit .back .blank .blank .back .arrow .arrow < 0 :=
  move1 .blank .back .blank .arrow .arrow .arrow strict020111

theorem strict202012 : orbit .back .blank .back .blank .arrow .back < 0 :=
  move0 .arrow .blank .arrow .blank .back .back strict101022

theorem strict110201 : orbit .arrow .arrow .blank .back .blank .arrow < 0 :=
  move2 .arrow .blank .arrow .blank .back .back strict101022

theorem strict101110 : orbit .arrow .blank .arrow .arrow .arrow .blank < 0 :=
  move1 .blank .arrow .arrow .back .blank .arrow strict011201

theorem strict022202 : orbit .blank .back .back .back .blank .back < 0 :=
  move2 .blank .back .back .blank .back .arrow strict022021

theorem strict200122 : orbit .back .blank .blank .arrow .back .back < 0 :=
  move1 .blank .back .blank .back .back .back strict020222

theorem strict121001 : orbit .arrow .back .arrow .blank .blank .arrow < 0 :=
  move0 .back .blank .blank .back .arrow .arrow strict200211

theorem strict220101 : orbit .back .back .blank .arrow .blank .arrow < 0 :=
  move2 .back .blank .back .blank .arrow .back strict202012

theorem strict110110 : orbit .arrow .arrow .blank .arrow .arrow .blank < 0 :=
  move1 .arrow .arrow .blank .back .blank .arrow strict110201

theorem strict211010 : orbit .back .arrow .arrow .blank .arrow .blank < 0 :=
  move0 .arrow .blank .arrow .arrow .arrow .blank strict101110

theorem strict202120 : orbit .back .blank .back .arrow .back .blank < 0 :=
  move1 .blank .back .back .back .blank .back strict022202

theorem strict112002 : orbit .arrow .arrow .back .blank .blank .back < 0 :=
  move0 .back .blank .blank .arrow .back .back strict200122

theorem strict220210 : orbit .back .back .blank .back .arrow .blank < 0 :=
  move1 .back .back .blank .arrow .blank .arrow strict220101

theorem strict211100 : orbit .back .arrow .arrow .arrow .blank .blank < 0 :=
  move0 .arrow .arrow .blank .arrow .arrow .blank strict110110

theorem strict112020 : orbit .arrow .arrow .back .blank .back .blank < 0 :=
  move0 .back .blank .back .arrow .back .blank strict202120

theorem strict121200 : orbit .arrow .back .arrow .back .blank .blank < 0 :=
  move0 .back .back .blank .back .arrow .blank strict220210

end Chc
