import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 001111 in pair order 01,02,03,12,13,23. -/
theorem value001111 : orbit .blank .blank .arrow .arrow .arrow .arrow = -1307507117269839987712000 := by decide +kernel

theorem strict001111 : orbit .blank .blank .arrow .arrow .arrow .arrow < 0 := by
  rw [value001111]
  decide

theorem strict011011 : orbit .blank .arrow .arrow .blank .arrow .arrow < 0 :=
  move0 .blank .blank .arrow .arrow .arrow .arrow strict001111

theorem strict001211 : orbit .blank .blank .arrow .back .arrow .arrow < 0 :=
  move1 .blank .blank .arrow .arrow .arrow .arrow strict001111

theorem strict010112 : orbit .blank .arrow .blank .arrow .arrow .back < 0 :=
  move2 .blank .blank .arrow .arrow .arrow .arrow strict001111

theorem strict101011 : orbit .arrow .blank .arrow .blank .arrow .arrow < 0 :=
  move1 .blank .arrow .arrow .blank .arrow .arrow strict011011

theorem strict011102 : orbit .blank .arrow .arrow .arrow .blank .back < 0 :=
  move2 .blank .arrow .arrow .blank .arrow .arrow strict011011

theorem strict021011 : orbit .blank .back .arrow .blank .arrow .arrow < 0 :=
  move0 .blank .blank .arrow .back .arrow .arrow strict001211

theorem strict010122 : orbit .blank .arrow .blank .arrow .back .back < 0 :=
  move2 .blank .blank .arrow .back .arrow .arrow strict001211

theorem strict100221 : orbit .arrow .blank .blank .back .back .arrow < 0 :=
  move1 .blank .arrow .blank .arrow .arrow .back strict010112

theorem strict201011 : orbit .back .blank .arrow .blank .arrow .arrow < 0 :=
  move0 .arrow .blank .arrow .blank .arrow .arrow strict101011

theorem strict110102 : orbit .arrow .arrow .blank .arrow .blank .back < 0 :=
  move2 .arrow .blank .arrow .blank .arrow .arrow strict101011

theorem strict101220 : orbit .arrow .blank .arrow .back .back .blank < 0 :=
  move1 .blank .arrow .arrow .arrow .blank .back strict011102

theorem strict012102 : orbit .blank .arrow .back .arrow .blank .back < 0 :=
  move2 .blank .back .arrow .blank .arrow .arrow strict021011

theorem strict100222 : orbit .arrow .blank .blank .back .back .back < 0 :=
  move1 .blank .arrow .blank .arrow .back .back strict010122

theorem strict222001 : orbit .back .back .back .blank .blank .arrow < 0 :=
  move0 .arrow .blank .blank .back .back .arrow strict100221

theorem strict210102 : orbit .back .arrow .blank .arrow .blank .back < 0 :=
  move2 .back .blank .arrow .blank .arrow .arrow strict201011

theorem strict110220 : orbit .arrow .arrow .blank .back .back .blank < 0 :=
  move1 .arrow .arrow .blank .arrow .blank .back strict110102

theorem strict222010 : orbit .back .back .back .blank .arrow .blank < 0 :=
  move0 .arrow .blank .arrow .back .back .blank strict101220

theorem strict102220 : orbit .arrow .blank .back .back .back .blank < 0 :=
  move1 .blank .arrow .back .arrow .blank .back strict012102

theorem strict222002 : orbit .back .back .back .blank .blank .back < 0 :=
  move0 .arrow .blank .blank .back .back .back strict100222

theorem strict120220 : orbit .arrow .back .blank .back .back .blank < 0 :=
  move1 .back .arrow .blank .arrow .blank .back strict210102

theorem strict222100 : orbit .back .back .back .arrow .blank .blank < 0 :=
  move0 .arrow .arrow .blank .back .back .blank strict110220

theorem strict222020 : orbit .back .back .back .blank .back .blank < 0 :=
  move0 .arrow .blank .back .back .back .blank strict102220

theorem strict222200 : orbit .back .back .back .back .blank .blank < 0 :=
  move0 .arrow .back .blank .back .back .blank strict120220

end Chc
