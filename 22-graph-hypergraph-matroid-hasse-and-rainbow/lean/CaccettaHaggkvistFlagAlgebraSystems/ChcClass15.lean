import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 001122 in pair order 01,02,03,12,13,23. -/
theorem value001122 : orbit .blank .blank .arrow .arrow .back .back = -99461349602483712000 := by decide +kernel

theorem strict001122 : orbit .blank .blank .arrow .arrow .back .back < 0 := by
  rw [value001122]
  decide

theorem strict012012 : orbit .blank .arrow .back .blank .arrow .back < 0 :=
  move0 .blank .blank .arrow .arrow .back .back strict001122

theorem strict001222 : orbit .blank .blank .arrow .back .back .back < 0 :=
  move1 .blank .blank .arrow .arrow .back .back strict001122

theorem strict010211 : orbit .blank .arrow .blank .back .arrow .arrow < 0 :=
  move2 .blank .blank .arrow .arrow .back .back strict001122

theorem strict102021 : orbit .arrow .blank .back .blank .back .arrow < 0 :=
  move1 .blank .arrow .back .blank .arrow .back strict012012

theorem strict021101 : orbit .blank .back .arrow .arrow .blank .arrow < 0 :=
  move2 .blank .arrow .back .blank .arrow .back strict012012

theorem strict022012 : orbit .blank .back .back .blank .arrow .back < 0 :=
  move0 .blank .blank .arrow .back .back .back strict001222

theorem strict010221 : orbit .blank .arrow .blank .back .back .arrow < 0 :=
  move2 .blank .blank .arrow .back .back .back strict001222

theorem strict100111 : orbit .arrow .blank .blank .arrow .arrow .arrow < 0 :=
  move1 .blank .arrow .blank .back .arrow .arrow strict010211

theorem strict202021 : orbit .back .blank .back .blank .back .arrow < 0 :=
  move0 .arrow .blank .back .blank .back .arrow strict102021

theorem strict120202 : orbit .arrow .back .blank .back .blank .back < 0 :=
  move2 .arrow .blank .back .blank .back .arrow strict102021

theorem strict201210 : orbit .back .blank .arrow .back .arrow .blank < 0 :=
  move1 .blank .back .arrow .arrow .blank .arrow strict021101

theorem strict022101 : orbit .blank .back .back .arrow .blank .arrow < 0 :=
  move2 .blank .back .back .blank .arrow .back strict022012

theorem strict100112 : orbit .arrow .blank .blank .arrow .arrow .back < 0 :=
  move1 .blank .arrow .blank .back .back .arrow strict010221

theorem strict211001 : orbit .back .arrow .arrow .blank .blank .arrow < 0 :=
  move0 .arrow .blank .blank .arrow .arrow .arrow strict100111

theorem strict220202 : orbit .back .back .blank .back .blank .back < 0 :=
  move2 .back .blank .back .blank .back .arrow strict202021

theorem strict210120 : orbit .back .arrow .blank .arrow .back .blank < 0 :=
  move1 .arrow .back .blank .back .blank .back strict120202

theorem strict121010 : orbit .arrow .back .arrow .blank .arrow .blank < 0 :=
  move0 .back .blank .arrow .back .arrow .blank strict201210

theorem strict202210 : orbit .back .blank .back .back .arrow .blank < 0 :=
  move1 .blank .back .back .arrow .blank .arrow strict022101

theorem strict211002 : orbit .back .arrow .arrow .blank .blank .back < 0 :=
  move0 .arrow .blank .blank .arrow .arrow .back strict100112

theorem strict220120 : orbit .back .back .blank .arrow .back .blank < 0 :=
  move1 .back .back .blank .back .blank .back strict220202

theorem strict112100 : orbit .arrow .arrow .back .arrow .blank .blank < 0 :=
  move0 .back .arrow .blank .arrow .back .blank strict210120

theorem strict121020 : orbit .arrow .back .arrow .blank .back .blank < 0 :=
  move0 .back .blank .back .back .arrow .blank strict202210

theorem strict112200 : orbit .arrow .arrow .back .back .blank .blank < 0 :=
  move0 .back .back .blank .arrow .back .blank strict220120

end Chc
