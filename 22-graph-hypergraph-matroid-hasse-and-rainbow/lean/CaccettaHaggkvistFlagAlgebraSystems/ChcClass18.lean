import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 002111 in pair order 01,02,03,12,13,23. -/
theorem value002111 : orbit .blank .blank .back .arrow .arrow .arrow = -95444762602483712000 := by decide +kernel

theorem strict002111 : orbit .blank .blank .back .arrow .arrow .arrow < 0 := by
  rw [value002111]
  decide

theorem strict011021 : orbit .blank .arrow .arrow .blank .back .arrow < 0 :=
  move0 .blank .blank .back .arrow .arrow .arrow strict002111

theorem strict002211 : orbit .blank .blank .back .back .arrow .arrow < 0 :=
  move1 .blank .blank .back .arrow .arrow .arrow strict002111

theorem strict020112 : orbit .blank .back .blank .arrow .arrow .back < 0 :=
  move2 .blank .blank .back .arrow .arrow .arrow strict002111

theorem strict101012 : orbit .arrow .blank .arrow .blank .arrow .back < 0 :=
  move1 .blank .arrow .arrow .blank .back .arrow strict011021

theorem strict011202 : orbit .blank .arrow .arrow .back .blank .back < 0 :=
  move2 .blank .arrow .arrow .blank .back .arrow strict011021

theorem strict021021 : orbit .blank .back .arrow .blank .back .arrow < 0 :=
  move0 .blank .blank .back .back .arrow .arrow strict002211

theorem strict020122 : orbit .blank .back .blank .arrow .back .back < 0 :=
  move2 .blank .blank .back .back .arrow .arrow strict002211

theorem strict200221 : orbit .back .blank .blank .back .back .arrow < 0 :=
  move1 .blank .back .blank .arrow .arrow .back strict020112

theorem strict201012 : orbit .back .blank .arrow .blank .arrow .back < 0 :=
  move0 .arrow .blank .arrow .blank .arrow .back strict101012

theorem strict110101 : orbit .arrow .arrow .blank .arrow .blank .arrow < 0 :=
  move2 .arrow .blank .arrow .blank .arrow .back strict101012

theorem strict101120 : orbit .arrow .blank .arrow .arrow .back .blank < 0 :=
  move1 .blank .arrow .arrow .back .blank .back strict011202

theorem strict012202 : orbit .blank .arrow .back .back .blank .back < 0 :=
  move2 .blank .back .arrow .blank .back .arrow strict021021

theorem strict200222 : orbit .back .blank .blank .back .back .back < 0 :=
  move1 .blank .back .blank .arrow .back .back strict020122

theorem strict122001 : orbit .arrow .back .back .blank .blank .arrow < 0 :=
  move0 .back .blank .blank .back .back .arrow strict200221

theorem strict210101 : orbit .back .arrow .blank .arrow .blank .arrow < 0 :=
  move2 .back .blank .arrow .blank .arrow .back strict201012

theorem strict110210 : orbit .arrow .arrow .blank .back .arrow .blank < 0 :=
  move1 .arrow .arrow .blank .arrow .blank .arrow strict110101

theorem strict212010 : orbit .back .arrow .back .blank .arrow .blank < 0 :=
  move0 .arrow .blank .arrow .arrow .back .blank strict101120

theorem strict102120 : orbit .arrow .blank .back .arrow .back .blank < 0 :=
  move1 .blank .arrow .back .back .blank .back strict012202

theorem strict122002 : orbit .arrow .back .back .blank .blank .back < 0 :=
  move0 .back .blank .blank .back .back .back strict200222

theorem strict120210 : orbit .arrow .back .blank .back .arrow .blank < 0 :=
  move1 .back .arrow .blank .arrow .blank .arrow strict210101

theorem strict221100 : orbit .back .back .arrow .arrow .blank .blank < 0 :=
  move0 .arrow .arrow .blank .back .arrow .blank strict110210

theorem strict212020 : orbit .back .arrow .back .blank .back .blank < 0 :=
  move0 .arrow .blank .back .arrow .back .blank strict102120

theorem strict221200 : orbit .back .back .arrow .back .blank .blank < 0 :=
  move0 .arrow .back .blank .back .arrow .blank strict120210

end Chc
