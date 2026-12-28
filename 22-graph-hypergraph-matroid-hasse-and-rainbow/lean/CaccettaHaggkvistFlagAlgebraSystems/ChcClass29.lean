import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 012222 in pair order 01,02,03,12,13,23. -/
theorem value012222 : orbit .blank .arrow .back .back .back .back = -7053987043793669504640000 := by decide +kernel

theorem strict012222 : orbit .blank .arrow .back .back .back .back < 0 := by
  rw [value012222]
  decide

theorem strict022122 : orbit .blank .back .back .arrow .back .back < 0 :=
  move0 .blank .arrow .back .back .back .back strict012222

theorem strict102122 : orbit .arrow .blank .back .arrow .back .back < 0 :=
  move1 .blank .arrow .back .back .back .back strict012222

theorem strict021221 : orbit .blank .back .arrow .back .back .arrow < 0 :=
  move2 .blank .arrow .back .back .back .back strict012222

theorem strict202222 : orbit .back .blank .back .back .back .back < 0 :=
  move1 .blank .back .back .arrow .back .back strict022122

theorem strict022211 : orbit .blank .back .back .back .arrow .arrow < 0 :=
  move2 .blank .back .back .arrow .back .back strict022122

theorem strict212022 : orbit .back .arrow .back .blank .back .back < 0 :=
  move0 .arrow .blank .back .arrow .back .back strict102122

theorem strict120211 : orbit .arrow .back .blank .back .arrow .arrow < 0 :=
  move2 .arrow .blank .back .arrow .back .back strict102122

theorem strict201112 : orbit .back .blank .arrow .arrow .arrow .back < 0 :=
  move1 .blank .back .arrow .back .back .arrow strict021221

theorem strict122022 : orbit .arrow .back .back .blank .back .back < 0 :=
  move0 .back .blank .back .back .back .back strict202222

theorem strict220221 : orbit .back .back .blank .back .back .arrow < 0 :=
  move2 .back .blank .back .back .back .back strict202222

theorem strict202111 : orbit .back .blank .back .arrow .arrow .arrow < 0 :=
  move1 .blank .back .back .back .arrow .arrow strict022211

theorem strict221201 : orbit .back .back .arrow .back .blank .arrow < 0 :=
  move2 .back .arrow .back .blank .back .back strict212022

theorem strict210111 : orbit .back .arrow .blank .arrow .arrow .arrow < 0 :=
  move1 .arrow .back .blank .back .arrow .arrow strict120211

theorem strict111012 : orbit .arrow .arrow .arrow .blank .arrow .back < 0 :=
  move0 .back .blank .arrow .arrow .arrow .back strict201112

theorem strict122201 : orbit .arrow .back .back .back .blank .arrow < 0 :=
  move2 .arrow .back .back .blank .back .back strict122022

theorem strict220112 : orbit .back .back .blank .arrow .arrow .back < 0 :=
  move1 .back .back .blank .back .back .arrow strict220221

theorem strict111021 : orbit .arrow .arrow .arrow .blank .back .arrow < 0 :=
  move0 .back .blank .back .arrow .arrow .arrow strict202111

theorem strict221110 : orbit .back .back .arrow .arrow .arrow .blank < 0 :=
  move1 .back .back .arrow .back .blank .arrow strict221201

theorem strict111101 : orbit .arrow .arrow .arrow .arrow .blank .arrow < 0 :=
  move0 .back .arrow .blank .arrow .arrow .arrow strict210111

theorem strict212110 : orbit .back .arrow .back .arrow .arrow .blank < 0 :=
  move1 .arrow .back .back .back .blank .arrow strict122201

theorem strict111202 : orbit .arrow .arrow .arrow .back .blank .back < 0 :=
  move0 .back .back .blank .arrow .arrow .back strict220112

theorem strict111210 : orbit .arrow .arrow .arrow .back .arrow .blank < 0 :=
  move0 .back .back .arrow .arrow .arrow .blank strict221110

theorem strict111120 : orbit .arrow .arrow .arrow .arrow .back .blank < 0 :=
  move0 .back .arrow .back .arrow .arrow .blank strict212110

end Chc
