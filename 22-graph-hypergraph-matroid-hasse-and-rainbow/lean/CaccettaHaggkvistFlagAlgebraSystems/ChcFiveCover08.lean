import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSym
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

set_option maxHeartbeats 1500000

theorem ext08 (s : Score) (hn : Negative s) : Extends s .blank .blank .arrow .blank .back .back := by
  intro d g i j
  cases d <;> cases g <;> cases i <;> cases j
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .back .blank .back .blank (move2 s .blank .blank .blank .arrow .blank .blank .back .blank .blank .back (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .back .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1))))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .back .blank .back .back (hn.2.2.2.2.1.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .back .blank .back .arrow (move2 s .blank .blank .blank .arrow .blank .blank .back .blank .arrow .back (move1 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .back (hn.2.2.2.1.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .back .arrow .back .blank (hn.2.2.2.2.2.1.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .back .arrow .back .back (hn.2.2.2.2.2.1.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .back .back .back .blank (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .back (hn.2.2.2.2.1.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .back .back .back .back (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .back .back (hn.2.2.2.2.2.1.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .blank .back .back .back .arrow (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .back (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.2))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .back .blank .back .blank (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .back .blank (hn.2.2.2.2.2.1.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .back .blank .back .back (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .back .back (hn.2.2.2.2.2.1.2.1))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .back .arrow .back .blank (hn.2.2.2.2.2.2.2.1.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .back .arrow .back .back (hn.2.2.2.2.2.2.2.1.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .back .back .back .blank (hn.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .arrow .back .back .back .back (hn.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .back .blank .back .blank (move1 s .blank .blank .blank .arrow .blank .blank .back .back .back .blank (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .back (hn.2.2.2.2.1.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .back .blank .back .back (move1 s .blank .blank .blank .arrow .blank .blank .back .back .back .back (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .back .back (hn.2.2.2.2.2.1.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .back .blank .back .arrow (move1 s .blank .blank .blank .arrow .blank .blank .back .back .back .arrow (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .back (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.2)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .back .arrow .back .blank (move1 s .blank .blank .blank .arrow .blank .arrow .back .back .back .blank (hn.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .back .arrow .back .back (move1 s .blank .blank .blank .arrow .blank .arrow .back .back .back .back (hn.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .back .back .back .blank (hn.2.2.2.2.2.2.2.2.2.1.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .back .back .back .back (hn.2.2.2.2.2.2.2.2.2.1.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .blank .back .back .back .back .arrow (hn.2.2.2.2.2.2.2.2.2.1.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .back .blank .back .blank (move0 s .blank .blank .blank .back .blank .arrow .arrow .blank .back .blank (move1 s .blank .blank .blank .back .blank .blank .back .arrow .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .back .blank .back .back (move0 s .blank .blank .blank .back .blank .arrow .arrow .blank .back .back (move1 s .blank .blank .blank .back .blank .blank .back .arrow .arrow .back (hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .back .blank .back .arrow (move0 s .blank .blank .blank .back .blank .arrow .arrow .blank .back .arrow (move1 s .blank .blank .blank .back .blank .blank .back .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .back .arrow .back .blank (move0 s .blank .blank .blank .back .blank .arrow .arrow .arrow .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .back .arrow .back .back (move0 s .blank .blank .blank .back .blank .arrow .arrow .arrow .back .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .back .back .back .blank (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .back .back .back .back (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .back .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .blank .back .back .back .arrow (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .back .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .back .blank .back .blank (move1 s .blank .blank .arrow .arrow .blank .blank .back .arrow .back .blank (move0 s .blank .blank .blank .back .blank .arrow .arrow .arrow .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .back .blank .back .back (move1 s .blank .blank .arrow .arrow .blank .blank .back .arrow .back .back (move0 s .blank .blank .blank .back .blank .arrow .arrow .arrow .back .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .back .arrow .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .back .arrow .back .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .back .back .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .arrow .back .back .back .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .back .back .blank .back .blank (move1 s .blank .blank .arrow .arrow .blank .blank .back .back .back .blank (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .back .back .blank .back .back (move1 s .blank .blank .arrow .arrow .blank .blank .back .back .back .back (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .back .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .back .back .blank .back .arrow (move1 s .blank .blank .arrow .arrow .blank .blank .back .back .back .arrow (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .back .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .back .back .arrow .back .blank (move1 s .blank .blank .arrow .arrow .blank .arrow .back .back .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .back .back .arrow .back .back (move1 s .blank .blank .arrow .arrow .blank .arrow .back .back .back .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .arrow .arrow .blank .back .back .back .back .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .back .blank .blank .arrow .back .back .blank .blank (move1 s .blank .blank .back .blank .blank .back .blank .arrow .back .blank (move2 s .blank .back .blank .blank .back .blank .blank .back .blank .back (move3 s .blank .back .blank .blank .back .blank .blank .blank .back .arrow (move2 s .blank .blank .back .blank .blank .back .blank .blank .arrow .back (move1 s .blank .blank .back .blank .blank .blank .arrow .back .blank .back (move0 s .blank .blank .blank .arrow .blank .back .blank .back .blank .back (hn.2.2.2.2.2.2.2.2.1.1)))))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .blank .back .blank .back .arrow (move0 s .blank .blank .blank .back .blank .back .arrow .blank .back .arrow (move1 s .blank .blank .blank .back .blank .blank .back .back .arrow .arrow (move2 s .blank .blank .blank .back .blank .blank .back .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))))
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .blank .back .arrow .back .blank (move0 s .blank .blank .blank .back .blank .back .arrow .arrow .back .blank (move1 s .blank .blank .blank .back .blank .arrow .back .back .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .blank .back .back .back .blank (move0 s .blank .blank .blank .back .blank .back .arrow .back .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .blank .back .back .back .arrow (move0 s .blank .blank .blank .back .blank .back .arrow .back .back .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .arrow .back .blank .back .blank (move0 s .blank .blank .arrow .back .blank .back .arrow .blank .back .blank (move1 s .blank .blank .arrow .back .blank .blank .back .back .arrow .blank (move0 s .blank .blank .blank .back .blank .arrow .back .back .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .arrow .back .arrow .back .blank (move0 s .blank .blank .arrow .back .blank .back .arrow .arrow .back .blank (move1 s .blank .blank .arrow .back .blank .arrow .back .back .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .back .back .blank .back .blank (move1 s .blank .blank .back .arrow .blank .blank .back .back .back .blank (move0 s .blank .blank .blank .back .blank .back .arrow .back .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .blank .back .back .blank .back .arrow (move1 s .blank .blank .back .arrow .blank .blank .back .back .back .arrow (move0 s .blank .blank .blank .back .blank .back .arrow .back .back .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
  · exact fun _ => move1 s .blank .blank .arrow .back .blank .back .arrow .back .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1

end Chc.Five
