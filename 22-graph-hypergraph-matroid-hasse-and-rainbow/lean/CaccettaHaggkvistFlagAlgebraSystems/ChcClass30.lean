import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 022221 in pair order 01,02,03,12,13,23. -/
theorem value022221 : orbit .blank .back .back .back .back .arrow = -96053215948608640000 := by decide +kernel

theorem strict022221 : orbit .blank .back .back .back .back .arrow < 0 := by
  rw [value022221]
  decide

theorem strict202112 : orbit .back .blank .back .arrow .arrow .back < 0 :=
  move1 .blank .back .back .back .back .arrow strict022221

theorem strict022222 : orbit .blank .back .back .back .back .back < 0 :=
  move2 .blank .back .back .back .back .arrow strict022221

theorem strict111022 : orbit .arrow .arrow .arrow .blank .back .back < 0 :=
  move0 .back .blank .back .arrow .arrow .back strict202112

theorem strict220111 : orbit .back .back .blank .arrow .arrow .arrow < 0 :=
  move2 .back .blank .back .arrow .arrow .back strict202112

theorem strict202122 : orbit .back .blank .back .arrow .back .back < 0 :=
  move1 .blank .back .back .back .back .back strict022222

theorem strict111201 : orbit .arrow .arrow .arrow .back .blank .arrow < 0 :=
  move2 .arrow .arrow .arrow .blank .back .back strict111022

theorem strict220211 : orbit .back .back .blank .back .arrow .arrow < 0 :=
  move1 .back .back .blank .arrow .arrow .arrow strict220111

theorem strict112022 : orbit .arrow .arrow .back .blank .back .back < 0 :=
  move0 .back .blank .back .arrow .back .back strict202122

theorem strict111110 : orbit .arrow .arrow .arrow .arrow .arrow .blank < 0 :=
  move1 .arrow .arrow .arrow .back .blank .arrow strict111201

theorem strict121201 : orbit .arrow .back .arrow .back .blank .arrow < 0 :=
  move0 .back .back .blank .back .arrow .arrow strict220211

theorem strict211110 : orbit .back .arrow .arrow .arrow .arrow .blank < 0 :=
  move0 .arrow .arrow .arrow .arrow .arrow .blank strict111110

end Chc
