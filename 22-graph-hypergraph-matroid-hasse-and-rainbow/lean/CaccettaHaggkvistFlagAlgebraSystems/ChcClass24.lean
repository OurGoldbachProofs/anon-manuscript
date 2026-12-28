import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 011122 in pair order 01,02,03,12,13,23. -/
theorem value011122 : orbit .blank .arrow .arrow .arrow .back .back = -94471273009152640000 := by decide +kernel

theorem strict011122 : orbit .blank .arrow .arrow .arrow .back .back < 0 := by
  rw [value011122]
  decide

theorem strict012112 : orbit .blank .arrow .back .arrow .arrow .back < 0 :=
  move0 .blank .arrow .arrow .arrow .back .back strict011122

theorem strict101222 : orbit .arrow .blank .arrow .back .back .back < 0 :=
  move1 .blank .arrow .arrow .arrow .back .back strict011122

theorem strict011211 : orbit .blank .arrow .arrow .back .arrow .arrow < 0 :=
  move2 .blank .arrow .arrow .arrow .back .back strict011122

theorem strict102221 : orbit .arrow .blank .back .back .back .arrow < 0 :=
  move1 .blank .arrow .back .arrow .arrow .back strict012112

theorem strict021111 : orbit .blank .back .arrow .arrow .arrow .arrow < 0 :=
  move2 .blank .arrow .back .arrow .arrow .back strict012112

theorem strict222012 : orbit .back .back .back .blank .arrow .back < 0 :=
  move0 .arrow .blank .arrow .back .back .back strict101222

theorem strict110221 : orbit .arrow .arrow .blank .back .back .arrow < 0 :=
  move2 .arrow .blank .arrow .back .back .back strict101222

theorem strict101111 : orbit .arrow .blank .arrow .arrow .arrow .arrow < 0 :=
  move1 .blank .arrow .arrow .back .arrow .arrow strict011211

theorem strict222021 : orbit .back .back .back .blank .back .arrow < 0 :=
  move0 .arrow .blank .back .back .back .arrow strict102221

theorem strict120222 : orbit .arrow .back .blank .back .back .back < 0 :=
  move2 .arrow .blank .back .back .back .arrow strict102221

theorem strict201211 : orbit .back .blank .arrow .back .arrow .arrow < 0 :=
  move1 .blank .back .arrow .arrow .arrow .arrow strict021111

theorem strict222101 : orbit .back .back .back .arrow .blank .arrow < 0 :=
  move2 .back .back .back .blank .arrow .back strict222012

theorem strict110112 : orbit .arrow .arrow .blank .arrow .arrow .back < 0 :=
  move1 .arrow .arrow .blank .back .back .arrow strict110221

theorem strict211011 : orbit .back .arrow .arrow .blank .arrow .arrow < 0 :=
  move0 .arrow .blank .arrow .arrow .arrow .arrow strict101111

theorem strict222202 : orbit .back .back .back .back .blank .back < 0 :=
  move2 .back .back .back .blank .back .arrow strict222021

theorem strict210122 : orbit .back .arrow .blank .arrow .back .back < 0 :=
  move1 .arrow .back .blank .back .back .back strict120222

theorem strict121011 : orbit .arrow .back .arrow .blank .arrow .arrow < 0 :=
  move0 .back .blank .arrow .back .arrow .arrow strict201211

theorem strict222210 : orbit .back .back .back .back .arrow .blank < 0 :=
  move1 .back .back .back .arrow .blank .arrow strict222101

theorem strict211102 : orbit .back .arrow .arrow .arrow .blank .back < 0 :=
  move0 .arrow .arrow .blank .arrow .arrow .back strict110112

theorem strict222120 : orbit .back .back .back .arrow .back .blank < 0 :=
  move1 .back .back .back .back .blank .back strict222202

theorem strict112102 : orbit .arrow .arrow .back .arrow .blank .back < 0 :=
  move0 .back .arrow .blank .arrow .back .back strict210122

theorem strict121220 : orbit .arrow .back .arrow .back .back .blank < 0 :=
  move0 .back .back .back .back .arrow .blank strict222210

theorem strict112220 : orbit .arrow .arrow .back .back .back .blank < 0 :=
  move0 .back .back .back .arrow .back .blank strict222120

end Chc
