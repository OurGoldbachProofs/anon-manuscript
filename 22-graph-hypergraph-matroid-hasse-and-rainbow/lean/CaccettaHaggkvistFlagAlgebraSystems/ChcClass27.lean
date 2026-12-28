import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 012122 in pair order 01,02,03,12,13,23. -/
theorem value012122 : orbit .blank .arrow .back .arrow .back .back = -96059341288256640000 := by decide +kernel

theorem strict012122 : orbit .blank .arrow .back .arrow .back .back < 0 := by
  rw [value012122]
  decide

theorem strict102222 : orbit .arrow .blank .back .back .back .back < 0 :=
  move1 .blank .arrow .back .arrow .back .back strict012122

theorem strict021211 : orbit .blank .back .arrow .back .arrow .arrow < 0 :=
  move2 .blank .arrow .back .arrow .back .back strict012122

theorem strict222022 : orbit .back .back .back .blank .back .back < 0 :=
  move0 .arrow .blank .back .back .back .back strict102222

theorem strict120221 : orbit .arrow .back .blank .back .back .arrow < 0 :=
  move2 .arrow .blank .back .back .back .back strict102222

theorem strict201111 : orbit .back .blank .arrow .arrow .arrow .arrow < 0 :=
  move1 .blank .back .arrow .back .arrow .arrow strict021211

theorem strict222201 : orbit .back .back .back .back .blank .arrow < 0 :=
  move2 .back .back .back .blank .back .back strict222022

theorem strict210112 : orbit .back .arrow .blank .arrow .arrow .back < 0 :=
  move1 .arrow .back .blank .back .back .arrow strict120221

theorem strict111011 : orbit .arrow .arrow .arrow .blank .arrow .arrow < 0 :=
  move0 .back .blank .arrow .arrow .arrow .arrow strict201111

theorem strict222110 : orbit .back .back .back .arrow .arrow .blank < 0 :=
  move1 .back .back .back .back .blank .arrow strict222201

theorem strict111102 : orbit .arrow .arrow .arrow .arrow .blank .back < 0 :=
  move0 .back .arrow .blank .arrow .arrow .back strict210112

theorem strict111220 : orbit .arrow .arrow .arrow .back .back .blank < 0 :=
  move0 .back .back .back .arrow .arrow .blank strict222110

end Chc
