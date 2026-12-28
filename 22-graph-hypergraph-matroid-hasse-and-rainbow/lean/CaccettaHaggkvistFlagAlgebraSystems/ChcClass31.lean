import CaccettaHaggkvistFlagAlgebraSystems.ChcRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Exact slack for the canonical word 111111 in pair order 01,02,03,12,13,23. -/
theorem value111111 : orbit .arrow .arrow .arrow .arrow .arrow .arrow = -105180749106765568000 := by decide +kernel

theorem strict111111 : orbit .arrow .arrow .arrow .arrow .arrow .arrow < 0 := by
  rw [value111111]
  decide

theorem strict211111 : orbit .back .arrow .arrow .arrow .arrow .arrow < 0 :=
  move0 .arrow .arrow .arrow .arrow .arrow .arrow strict111111

theorem strict111211 : orbit .arrow .arrow .arrow .back .arrow .arrow < 0 :=
  move1 .arrow .arrow .arrow .arrow .arrow .arrow strict111111

theorem strict111112 : orbit .arrow .arrow .arrow .arrow .arrow .back < 0 :=
  move2 .arrow .arrow .arrow .arrow .arrow .arrow strict111111

theorem strict121211 : orbit .arrow .back .arrow .back .arrow .arrow < 0 :=
  move1 .back .arrow .arrow .arrow .arrow .arrow strict211111

theorem strict211112 : orbit .back .arrow .arrow .arrow .arrow .back < 0 :=
  move2 .back .arrow .arrow .arrow .arrow .arrow strict211111

theorem strict221111 : orbit .back .back .arrow .arrow .arrow .arrow < 0 :=
  move0 .arrow .arrow .arrow .back .arrow .arrow strict111211

theorem strict111122 : orbit .arrow .arrow .arrow .arrow .back .back < 0 :=
  move2 .arrow .arrow .arrow .back .arrow .arrow strict111211

theorem strict111221 : orbit .arrow .arrow .arrow .back .back .arrow < 0 :=
  move1 .arrow .arrow .arrow .arrow .arrow .back strict111112

theorem strict221211 : orbit .back .back .arrow .back .arrow .arrow < 0 :=
  move0 .arrow .back .arrow .back .arrow .arrow strict121211

theorem strict112122 : orbit .arrow .arrow .back .arrow .back .back < 0 :=
  move2 .arrow .back .arrow .back .arrow .arrow strict121211

theorem strict121221 : orbit .arrow .back .arrow .back .back .arrow < 0 :=
  move1 .back .arrow .arrow .arrow .arrow .back strict211112

theorem strict212112 : orbit .back .arrow .back .arrow .arrow .back < 0 :=
  move2 .back .back .arrow .arrow .arrow .arrow strict221111

theorem strict111222 : orbit .arrow .arrow .arrow .back .back .back < 0 :=
  move1 .arrow .arrow .arrow .arrow .back .back strict111122

theorem strict222111 : orbit .back .back .back .arrow .arrow .arrow < 0 :=
  move0 .arrow .arrow .arrow .back .back .arrow strict111221

theorem strict212122 : orbit .back .arrow .back .arrow .back .back < 0 :=
  move2 .back .back .arrow .back .arrow .arrow strict221211

theorem strict112222 : orbit .arrow .arrow .back .back .back .back < 0 :=
  move1 .arrow .arrow .back .arrow .back .back strict112122

theorem strict222211 : orbit .back .back .back .back .arrow .arrow < 0 :=
  move0 .arrow .back .arrow .back .back .arrow strict121221

theorem strict122221 : orbit .arrow .back .back .back .back .arrow < 0 :=
  move1 .back .arrow .back .arrow .arrow .back strict212112

theorem strict222112 : orbit .back .back .back .arrow .arrow .back < 0 :=
  move0 .arrow .arrow .arrow .back .back .back strict111222

theorem strict122222 : orbit .arrow .back .back .back .back .back < 0 :=
  move1 .back .arrow .back .arrow .back .back strict212122

theorem strict222122 : orbit .back .back .back .arrow .back .back < 0 :=
  move0 .arrow .arrow .back .back .back .back strict112222

theorem strict222221 : orbit .back .back .back .back .back .arrow < 0 :=
  move0 .arrow .back .back .back .back .arrow strict122221

theorem strict222222 : orbit .back .back .back .back .back .back < 0 :=
  move0 .arrow .back .back .back .back .back strict122222

end Chc
