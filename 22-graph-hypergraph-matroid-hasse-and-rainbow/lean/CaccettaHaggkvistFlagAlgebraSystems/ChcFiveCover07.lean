import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSym
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

set_option maxHeartbeats 1500000

theorem ext07 (s : Score) (hn : Negative s) : Extends s .blank .blank .arrow .blank .arrow .back := by
  intro d g i j
  cases d <;> cases g <;> cases i <;> cases j
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .blank (move2 s .blank .blank .blank .arrow .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1))))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .back (hn.2.2.2.1.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .arrow (move2 s .blank .blank .blank .arrow .blank .blank .arrow .blank .arrow .back (hn.2.2.2.1.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .arrow .arrow .back .blank (hn.2.2.2.2.1.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .arrow .arrow .back .back (hn.2.2.2.2.1.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .arrow .back .back .blank (move2 s .blank .blank .blank .arrow .blank .blank .arrow .arrow .blank .back (hn.2.2.2.1.2.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .arrow .back .back .back (move2 s .blank .blank .blank .arrow .blank .blank .arrow .arrow .back .back (hn.2.2.2.2.1.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .arrow .back .back .arrow (move2 s .blank .blank .blank .arrow .blank .blank .arrow .arrow .arrow .back (hn.2.2.2.2.1.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .arrow .blank .back .blank (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .blank (hn.2.2.2.2.1.2.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .arrow .blank .back .back (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .back (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.2))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .arrow .blank .back .arrow (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .arrow (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .back .blank (hn.2.2.2.2.2.2.1.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .back .back (hn.2.2.2.2.2.2.1.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .arrow .back .back .blank (hn.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .arrow .back .back .back (hn.2.2.2.2.2.2.2.1.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .arrow .back .back .arrow (hn.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .arrow .blank .back .blank (move1 s .blank .blank .blank .arrow .blank .blank .back .back .arrow .blank (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .arrow (hn.2.2.2.2.1.2.2.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .arrow .blank .back .arrow (move1 s .blank .blank .blank .arrow .blank .blank .back .back .arrow .arrow (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .arrow (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .arrow .arrow .back .blank (move1 s .blank .blank .blank .arrow .blank .arrow .back .back .arrow .blank (hn.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .arrow .back .back .blank (hn.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .arrow .back .back .arrow (hn.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .arrow .blank .back .blank (move0 s .blank .blank .blank .arrow .blank .arrow .arrow .blank .back .blank (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .blank (hn.2.2.2.2.1.2.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .arrow .blank .back .back (move0 s .blank .blank .blank .arrow .blank .arrow .arrow .blank .back .back (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .back (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.2)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .arrow .blank .back .arrow (move0 s .blank .blank .blank .arrow .blank .arrow .arrow .blank .back .arrow (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .arrow (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .arrow .arrow .back .blank (move0 s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .back .blank (hn.2.2.2.2.2.2.1.2.1))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .arrow .arrow .back .back (move0 s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .back .back (hn.2.2.2.2.2.2.1.2.2.1))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .arrow .back .back .blank (move0 s .blank .blank .blank .arrow .blank .arrow .arrow .back .back .blank (hn.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .arrow .back .back .back (move0 s .blank .blank .blank .arrow .blank .arrow .arrow .back .back .back (hn.2.2.2.2.2.2.2.1.1))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .arrow .back .back .arrow (move0 s .blank .blank .blank .arrow .blank .arrow .arrow .back .back .arrow (hn.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .arrow .blank .back .blank (move1 s .blank .blank .arrow .arrow .blank .blank .back .arrow .arrow .blank (move0 s .blank .blank .blank .back .blank .arrow .arrow .arrow .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .arrow .blank .back .back (move1 s .blank .blank .arrow .arrow .blank .blank .back .arrow .arrow .back (move0 s .blank .blank .blank .back .blank .arrow .arrow .arrow .arrow .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .arrow .blank .back .arrow (move1 s .blank .blank .arrow .arrow .blank .blank .back .arrow .arrow .arrow (move0 s .blank .blank .blank .back .blank .arrow .arrow .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .arrow .arrow .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .arrow .arrow .back .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .arrow .back .back .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .back .arrow .blank .back .blank (move1 s .blank .blank .arrow .arrow .blank .blank .back .back .arrow .blank (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .back .arrow .blank .back .arrow (move1 s .blank .blank .arrow .arrow .blank .blank .back .back .arrow .arrow (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .blank .arrow .blank .back .blank (move0 s .blank .blank .blank .arrow .blank .back .arrow .blank .back .blank (move1 s .blank .blank .blank .arrow .blank .blank .back .back .arrow .blank (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .arrow (hn.2.2.2.2.1.2.2.2.2.2.1))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .blank .arrow .blank .back .arrow (move0 s .blank .blank .blank .arrow .blank .back .arrow .blank .back .arrow (move1 s .blank .blank .blank .arrow .blank .blank .back .back .arrow .arrow (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .arrow (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.1))))
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .blank .arrow .arrow .back .blank (move0 s .blank .blank .blank .arrow .blank .back .arrow .arrow .back .blank (move1 s .blank .blank .blank .arrow .blank .arrow .back .back .arrow .blank (hn.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .blank .arrow .back .back .blank (move0 s .blank .blank .blank .arrow .blank .back .arrow .back .back .blank (hn.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .blank .arrow .back .back .arrow (move0 s .blank .blank .blank .arrow .blank .back .arrow .back .back .arrow (hn.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2))
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .arrow .arrow .blank .back .blank (move0 s .blank .blank .arrow .arrow .blank .back .arrow .blank .back .blank (move1 s .blank .blank .arrow .arrow .blank .blank .back .back .arrow .blank (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .arrow .arrow .blank .back .arrow (move0 s .blank .blank .arrow .arrow .blank .back .arrow .blank .back .arrow (move1 s .blank .blank .arrow .arrow .blank .blank .back .back .arrow .arrow (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))
  · exact fun _ => move0 s .blank .blank .arrow .arrow .blank .arrow .back .back .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move0 s .blank .blank .arrow .arrow .blank .arrow .back .back .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move0 s .blank .blank .arrow .arrow .blank .arrow .back .back .back .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .back .arrow .blank .back .blank (move1 s .blank .blank .back .arrow .blank .blank .back .back .arrow .blank (move0 s .blank .blank .blank .back .blank .back .arrow .back .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .back .arrow .blank .back .arrow (move1 s .blank .blank .back .arrow .blank .blank .back .back .arrow .arrow (move0 s .blank .blank .blank .back .blank .back .arrow .back .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)))
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1

end Chc.Five
