import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 000111 in pair order 01,02,03,12,13,23. -/
theorem value000111 : orbit .blank .blank .blank .arrow .arrow .arrow = -102206590019686784000 := by decide +kernel

theorem strict000111 : orbit .blank .blank .blank .arrow .arrow .arrow < 0 := by
  rw [value000111]
  decide

theorem strict011001 : orbit .blank .arrow .arrow .blank .blank .arrow < 0 :=
  move0 .blank .blank .blank .arrow .arrow .arrow strict000111

theorem strict000211 : orbit .blank .blank .blank .back .arrow .arrow < 0 :=
  move1 .blank .blank .blank .arrow .arrow .arrow strict000111

theorem strict000112 : orbit .blank .blank .blank .arrow .arrow .back < 0 :=
  move2 .blank .blank .blank .arrow .arrow .arrow strict000111

theorem strict101010 : orbit .arrow .blank .arrow .blank .arrow .blank < 0 :=
  move1 .blank .arrow .arrow .blank .blank .arrow strict011001

theorem strict011002 : orbit .blank .arrow .arrow .blank .blank .back < 0 :=
  move2 .blank .arrow .arrow .blank .blank .arrow strict011001

theorem strict021001 : orbit .blank .back .arrow .blank .blank .arrow < 0 :=
  move0 .blank .blank .blank .back .arrow .arrow strict000211

theorem strict000122 : orbit .blank .blank .blank .arrow .back .back < 0 :=
  move2 .blank .blank .blank .back .arrow .arrow strict000211

theorem strict000221 : orbit .blank .blank .blank .back .back .arrow < 0 :=
  move1 .blank .blank .blank .arrow .arrow .back strict000112

theorem strict201010 : orbit .back .blank .arrow .blank .arrow .blank < 0 :=
  move0 .arrow .blank .arrow .blank .arrow .blank strict101010

theorem strict110100 : orbit .arrow .arrow .blank .arrow .blank .blank < 0 :=
  move2 .arrow .blank .arrow .blank .arrow .blank strict101010

theorem strict101020 : orbit .arrow .blank .arrow .blank .back .blank < 0 :=
  move1 .blank .arrow .arrow .blank .blank .back strict011002

theorem strict012002 : orbit .blank .arrow .back .blank .blank .back < 0 :=
  move2 .blank .back .arrow .blank .blank .arrow strict021001

theorem strict000222 : orbit .blank .blank .blank .back .back .back < 0 :=
  move1 .blank .blank .blank .arrow .back .back strict000122

theorem strict022001 : orbit .blank .back .back .blank .blank .arrow < 0 :=
  move0 .blank .blank .blank .back .back .arrow strict000221

theorem strict210100 : orbit .back .arrow .blank .arrow .blank .blank < 0 :=
  move2 .back .blank .arrow .blank .arrow .blank strict201010

theorem strict110200 : orbit .arrow .arrow .blank .back .blank .blank < 0 :=
  move1 .arrow .arrow .blank .arrow .blank .blank strict110100

theorem strict202010 : orbit .back .blank .back .blank .arrow .blank < 0 :=
  move0 .arrow .blank .arrow .blank .back .blank strict101020

theorem strict102020 : orbit .arrow .blank .back .blank .back .blank < 0 :=
  move1 .blank .arrow .back .blank .blank .back strict012002

theorem strict022002 : orbit .blank .back .back .blank .blank .back < 0 :=
  move0 .blank .blank .blank .back .back .back strict000222

theorem strict120200 : orbit .arrow .back .blank .back .blank .blank < 0 :=
  move1 .back .arrow .blank .arrow .blank .blank strict210100

theorem strict220100 : orbit .back .back .blank .arrow .blank .blank < 0 :=
  move0 .arrow .arrow .blank .back .blank .blank strict110200

theorem strict202020 : orbit .back .blank .back .blank .back .blank < 0 :=
  move0 .arrow .blank .back .blank .back .blank strict102020

theorem strict220200 : orbit .back .back .blank .back .blank .blank < 0 :=
  move0 .arrow .back .blank .back .blank .blank strict120200

end Chc
