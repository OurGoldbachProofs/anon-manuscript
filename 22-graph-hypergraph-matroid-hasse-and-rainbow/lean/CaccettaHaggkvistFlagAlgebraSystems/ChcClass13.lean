import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 001112 in pair order 01,02,03,12,13,23. -/
theorem value001112 : orbit .blank .blank .arrow .arrow .arrow .back = -21908599196894221235712000 := by decide +kernel

theorem strict001112 : orbit .blank .blank .arrow .arrow .arrow .back < 0 := by
  rw [value001112]
  decide

theorem strict011012 : orbit .blank .arrow .arrow .blank .arrow .back < 0 :=
  move0 .blank .blank .arrow .arrow .arrow .back strict001112

theorem strict001221 : orbit .blank .blank .arrow .back .back .arrow < 0 :=
  move1 .blank .blank .arrow .arrow .arrow .back strict001112

theorem strict010111 : orbit .blank .arrow .blank .arrow .arrow .arrow < 0 :=
  move2 .blank .blank .arrow .arrow .arrow .back strict001112

theorem strict101021 : orbit .arrow .blank .arrow .blank .back .arrow < 0 :=
  move1 .blank .arrow .arrow .blank .arrow .back strict011012

theorem strict011101 : orbit .blank .arrow .arrow .arrow .blank .arrow < 0 :=
  move2 .blank .arrow .arrow .blank .arrow .back strict011012

theorem strict022011 : orbit .blank .back .back .blank .arrow .arrow < 0 :=
  move0 .blank .blank .arrow .back .back .arrow strict001221

theorem strict010222 : orbit .blank .arrow .blank .back .back .back < 0 :=
  move2 .blank .blank .arrow .back .back .arrow strict001221

theorem strict100211 : orbit .arrow .blank .blank .back .arrow .arrow < 0 :=
  move1 .blank .arrow .blank .arrow .arrow .arrow strict010111

theorem strict202011 : orbit .back .blank .back .blank .arrow .arrow < 0 :=
  move0 .arrow .blank .arrow .blank .back .arrow strict101021

theorem strict110202 : orbit .arrow .arrow .blank .back .blank .back < 0 :=
  move2 .arrow .blank .arrow .blank .back .arrow strict101021

theorem strict101210 : orbit .arrow .blank .arrow .back .arrow .blank < 0 :=
  move1 .blank .arrow .arrow .arrow .blank .arrow strict011101

theorem strict022102 : orbit .blank .back .back .arrow .blank .back < 0 :=
  move2 .blank .back .back .blank .arrow .arrow strict022011

theorem strict100122 : orbit .arrow .blank .blank .arrow .back .back < 0 :=
  move1 .blank .arrow .blank .back .back .back strict010222

theorem strict221001 : orbit .back .back .arrow .blank .blank .arrow < 0 :=
  move0 .arrow .blank .blank .back .arrow .arrow strict100211

theorem strict220102 : orbit .back .back .blank .arrow .blank .back < 0 :=
  move2 .back .blank .back .blank .arrow .arrow strict202011

theorem strict110120 : orbit .arrow .arrow .blank .arrow .back .blank < 0 :=
  move1 .arrow .arrow .blank .back .blank .back strict110202

theorem strict221010 : orbit .back .back .arrow .blank .arrow .blank < 0 :=
  move0 .arrow .blank .arrow .back .arrow .blank strict101210

theorem strict202220 : orbit .back .blank .back .back .back .blank < 0 :=
  move1 .blank .back .back .arrow .blank .back strict022102

theorem strict212002 : orbit .back .arrow .back .blank .blank .back < 0 :=
  move0 .arrow .blank .blank .arrow .back .back strict100122

theorem strict220220 : orbit .back .back .blank .back .back .blank < 0 :=
  move1 .back .back .blank .arrow .blank .back strict220102

theorem strict212100 : orbit .back .arrow .back .arrow .blank .blank < 0 :=
  move0 .arrow .arrow .blank .arrow .back .blank strict110120

theorem strict122020 : orbit .arrow .back .back .blank .back .blank < 0 :=
  move0 .back .blank .back .back .back .blank strict202220

theorem strict122200 : orbit .arrow .back .back .back .blank .blank < 0 :=
  move0 .back .back .blank .back .back .blank strict220220

end Chc
