import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 011221 in pair order 01,02,03,12,13,23. -/
theorem value011221 : orbit .blank .arrow .arrow .back .back .arrow = -91298422390400640000 := by decide +kernel

theorem strict011221 : orbit .blank .arrow .arrow .back .back .arrow < 0 := by
  rw [value011221]
  decide

theorem strict022111 : orbit .blank .back .back .arrow .arrow .arrow < 0 :=
  move0 .blank .arrow .arrow .back .back .arrow strict011221

theorem strict101112 : orbit .arrow .blank .arrow .arrow .arrow .back < 0 :=
  move1 .blank .arrow .arrow .back .back .arrow strict011221

theorem strict011222 : orbit .blank .arrow .arrow .back .back .back < 0 :=
  move2 .blank .arrow .arrow .back .back .arrow strict011221

theorem strict202211 : orbit .back .blank .back .back .arrow .arrow < 0 :=
  move1 .blank .back .back .arrow .arrow .arrow strict022111

theorem strict022112 : orbit .blank .back .back .arrow .arrow .back < 0 :=
  move2 .blank .back .back .arrow .arrow .arrow strict022111

theorem strict211012 : orbit .back .arrow .arrow .blank .arrow .back < 0 :=
  move0 .arrow .blank .arrow .arrow .arrow .back strict101112

theorem strict110111 : orbit .arrow .arrow .blank .arrow .arrow .arrow < 0 :=
  move2 .arrow .blank .arrow .arrow .arrow .back strict101112

theorem strict101122 : orbit .arrow .blank .arrow .arrow .back .back < 0 :=
  move1 .blank .arrow .arrow .back .back .back strict011222

theorem strict121021 : orbit .arrow .back .arrow .blank .back .arrow < 0 :=
  move0 .back .blank .back .back .arrow .arrow strict202211

theorem strict220122 : orbit .back .back .blank .arrow .back .back < 0 :=
  move2 .back .blank .back .back .arrow .arrow strict202211

theorem strict202221 : orbit .back .blank .back .back .back .arrow < 0 :=
  move1 .blank .back .back .arrow .arrow .back strict022112

theorem strict211101 : orbit .back .arrow .arrow .arrow .blank .arrow < 0 :=
  move2 .back .arrow .arrow .blank .arrow .back strict211012

theorem strict110211 : orbit .arrow .arrow .blank .back .arrow .arrow < 0 :=
  move1 .arrow .arrow .blank .arrow .arrow .arrow strict110111

theorem strict212012 : orbit .back .arrow .back .blank .arrow .back < 0 :=
  move0 .arrow .blank .arrow .arrow .back .back strict101122

theorem strict112202 : orbit .arrow .arrow .back .back .blank .back < 0 :=
  move2 .arrow .back .arrow .blank .back .arrow strict121021

theorem strict220222 : orbit .back .back .blank .back .back .back < 0 :=
  move1 .back .back .blank .arrow .back .back strict220122

theorem strict122021 : orbit .arrow .back .back .blank .back .arrow < 0 :=
  move0 .back .blank .back .back .back .arrow strict202221

theorem strict121210 : orbit .arrow .back .arrow .back .arrow .blank < 0 :=
  move1 .back .arrow .arrow .arrow .blank .arrow strict211101

theorem strict221101 : orbit .back .back .arrow .arrow .blank .arrow < 0 :=
  move0 .arrow .arrow .blank .back .arrow .arrow strict110211

theorem strict112120 : orbit .arrow .arrow .back .arrow .back .blank < 0 :=
  move1 .arrow .arrow .back .back .blank .back strict112202

theorem strict122202 : orbit .arrow .back .back .back .blank .back < 0 :=
  move0 .back .back .blank .back .back .back strict220222

theorem strict221210 : orbit .back .back .arrow .back .arrow .blank < 0 :=
  move0 .arrow .back .arrow .back .arrow .blank strict121210

theorem strict212120 : orbit .back .arrow .back .arrow .back .blank < 0 :=
  move0 .arrow .arrow .back .arrow .back .blank strict112120

end Chc
