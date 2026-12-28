import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 002122 in pair order 01,02,03,12,13,23. -/
theorem value002122 : orbit .blank .blank .back .arrow .back .back = -105014765160691712000 := by decide +kernel

theorem strict002122 : orbit .blank .blank .back .arrow .back .back < 0 := by
  rw [value002122]
  decide

theorem strict012022 : orbit .blank .arrow .back .blank .back .back < 0 :=
  move0 .blank .blank .back .arrow .back .back strict002122

theorem strict002222 : orbit .blank .blank .back .back .back .back < 0 :=
  move1 .blank .blank .back .arrow .back .back strict002122

theorem strict020211 : orbit .blank .back .blank .back .arrow .arrow < 0 :=
  move2 .blank .blank .back .arrow .back .back strict002122

theorem strict102022 : orbit .arrow .blank .back .blank .back .back < 0 :=
  move1 .blank .arrow .back .blank .back .back strict012022

theorem strict021201 : orbit .blank .back .arrow .back .blank .arrow < 0 :=
  move2 .blank .arrow .back .blank .back .back strict012022

theorem strict022022 : orbit .blank .back .back .blank .back .back < 0 :=
  move0 .blank .blank .back .back .back .back strict002222

theorem strict020221 : orbit .blank .back .blank .back .back .arrow < 0 :=
  move2 .blank .blank .back .back .back .back strict002222

theorem strict200111 : orbit .back .blank .blank .arrow .arrow .arrow < 0 :=
  move1 .blank .back .blank .back .arrow .arrow strict020211

theorem strict202022 : orbit .back .blank .back .blank .back .back < 0 :=
  move0 .arrow .blank .back .blank .back .back strict102022

theorem strict120201 : orbit .arrow .back .blank .back .blank .arrow < 0 :=
  move2 .arrow .blank .back .blank .back .back strict102022

theorem strict201110 : orbit .back .blank .arrow .arrow .arrow .blank < 0 :=
  move1 .blank .back .arrow .back .blank .arrow strict021201

theorem strict022201 : orbit .blank .back .back .back .blank .arrow < 0 :=
  move2 .blank .back .back .blank .back .back strict022022

theorem strict200112 : orbit .back .blank .blank .arrow .arrow .back < 0 :=
  move1 .blank .back .blank .back .back .arrow strict020221

theorem strict111001 : orbit .arrow .arrow .arrow .blank .blank .arrow < 0 :=
  move0 .back .blank .blank .arrow .arrow .arrow strict200111

theorem strict220201 : orbit .back .back .blank .back .blank .arrow < 0 :=
  move2 .back .blank .back .blank .back .back strict202022

theorem strict210110 : orbit .back .arrow .blank .arrow .arrow .blank < 0 :=
  move1 .arrow .back .blank .back .blank .arrow strict120201

theorem strict111010 : orbit .arrow .arrow .arrow .blank .arrow .blank < 0 :=
  move0 .back .blank .arrow .arrow .arrow .blank strict201110

theorem strict202110 : orbit .back .blank .back .arrow .arrow .blank < 0 :=
  move1 .blank .back .back .back .blank .arrow strict022201

theorem strict111002 : orbit .arrow .arrow .arrow .blank .blank .back < 0 :=
  move0 .back .blank .blank .arrow .arrow .back strict200112

theorem strict220110 : orbit .back .back .blank .arrow .arrow .blank < 0 :=
  move1 .back .back .blank .back .blank .arrow strict220201

theorem strict111100 : orbit .arrow .arrow .arrow .arrow .blank .blank < 0 :=
  move0 .back .arrow .blank .arrow .arrow .blank strict210110

theorem strict111020 : orbit .arrow .arrow .arrow .blank .back .blank < 0 :=
  move0 .back .blank .back .arrow .arrow .blank strict202110

theorem strict111200 : orbit .arrow .arrow .arrow .back .blank .blank < 0 :=
  move0 .back .back .blank .arrow .arrow .blank strict220110

end Chc
