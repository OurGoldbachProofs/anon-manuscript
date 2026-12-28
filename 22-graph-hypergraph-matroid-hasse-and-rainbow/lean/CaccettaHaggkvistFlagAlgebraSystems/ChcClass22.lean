import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 011111 in pair order 01,02,03,12,13,23. -/
theorem value011111 : orbit .blank .arrow .arrow .arrow .arrow .arrow = -94278175810240640000 := by decide +kernel

theorem strict011111 : orbit .blank .arrow .arrow .arrow .arrow .arrow < 0 := by
  rw [value011111]
  decide

theorem strict101211 : orbit .arrow .blank .arrow .back .arrow .arrow < 0 :=
  move1 .blank .arrow .arrow .arrow .arrow .arrow strict011111

theorem strict011112 : orbit .blank .arrow .arrow .arrow .arrow .back < 0 :=
  move2 .blank .arrow .arrow .arrow .arrow .arrow strict011111

theorem strict221011 : orbit .back .back .arrow .blank .arrow .arrow < 0 :=
  move0 .arrow .blank .arrow .back .arrow .arrow strict101211

theorem strict110122 : orbit .arrow .arrow .blank .arrow .back .back < 0 :=
  move2 .arrow .blank .arrow .back .arrow .arrow strict101211

theorem strict101221 : orbit .arrow .blank .arrow .back .back .arrow < 0 :=
  move1 .blank .arrow .arrow .arrow .arrow .back strict011112

theorem strict212102 : orbit .back .arrow .back .arrow .blank .back < 0 :=
  move2 .back .back .arrow .blank .arrow .arrow strict221011

theorem strict110222 : orbit .arrow .arrow .blank .back .back .back < 0 :=
  move1 .arrow .arrow .blank .arrow .back .back strict110122

theorem strict222011 : orbit .back .back .back .blank .arrow .arrow < 0 :=
  move0 .arrow .blank .arrow .back .back .arrow strict101221

theorem strict122220 : orbit .arrow .back .back .back .back .blank < 0 :=
  move1 .back .arrow .back .arrow .blank .back strict212102

theorem strict222102 : orbit .back .back .back .arrow .blank .back < 0 :=
  move0 .arrow .arrow .blank .back .back .back strict110222

theorem strict222220 : orbit .back .back .back .back .back .blank < 0 :=
  move0 .arrow .back .back .back .back .blank strict122220

end Chc
