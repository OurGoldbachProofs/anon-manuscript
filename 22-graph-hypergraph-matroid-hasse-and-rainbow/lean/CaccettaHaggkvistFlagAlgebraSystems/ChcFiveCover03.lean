import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSym
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

set_option maxHeartbeats 1500000

theorem ext03 (s : Score) (hn : Negative s) : Extends s .blank .blank .blank .blank .arrow .back := by
  intro d g i j
  cases d <;> cases g <;> cases i <;> cases j
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .blank (move2 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .arrow (move2 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .blank (hn.2.1.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .back (hn.2.1.2.2.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move2 s .blank .blank .blank .blank .arrow .blank .blank .arrow .blank .back (move3 s .blank .blank .blank .blank .arrow .blank .blank .blank .arrow .arrow (move2 s .blank .blank .blank .blank .blank .arrow .blank .blank .arrow .arrow (move1 s .blank .blank .blank .blank .blank .blank .arrow .arrow .blank .arrow (hn.2.1.1))))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .arrow .back .back .back (move2 s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .back (hn.2.1.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .arrow .back .back .arrow (move2 s .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow .back (hn.2.1.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .arrow .arrow .blank .back .blank (move1 s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .blank (hn.2.1.2.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .arrow .arrow .blank .back .back (move1 s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .back (hn.2.1.2.2.2.2.2.2.2.2.2))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .arrow .arrow .blank .back .arrow (move1 s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .arrow (hn.2.1.2.2.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .arrow .arrow .arrow .back .blank (hn.2.2.1.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .arrow .arrow .arrow .back .back (hn.2.2.1.2.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.1.2.2.2.2.2.1
  · exact fun _ => hn.2.2.1.2.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .arrow .arrow .back .back .arrow (hn.2.2.1.2.2.2.2.2.2.1)
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .back .blank .arrow .back .blank (move2 s .blank .blank .blank .blank .back .blank .blank .back .blank .back (move3 s .blank .blank .blank .blank .back .blank .blank .blank .back .arrow (move1 s .blank .blank .blank .blank .arrow .blank .back .blank .blank .arrow (move2 s .blank .blank .blank .blank .blank .arrow .back .blank .arrow .blank (move1 s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .blank (hn.2.1.2.2.2.2.1))))))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .back .arrow .blank .back .arrow (move1 s .blank .blank .blank .blank .blank .blank .back .back .arrow .arrow (move2 s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .arrow (hn.2.1.2.2.2.2.2.2.2.2.1)))
  · exact fun _ => hn.2.2.1.2.2.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .back .back .arrow .back .blank (move2 s .blank .blank .blank .blank .back .blank .back .back .blank .back (move3 s .blank .blank .blank .blank .back .back .blank .blank .back .arrow (move1 s .blank .blank .blank .blank .arrow .blank .back .back .blank .arrow (move2 s .blank .blank .blank .blank .blank .arrow .back .arrow .arrow .blank (move1 s .blank .blank .blank .blank .blank .arrow .arrow .arrow .back .blank (hn.2.2.1.2.2.2.1))))))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => hn.2.2.1.2.2.2.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .arrow .blank .blank .blank .arrow .blank .back .blank (move0 s .blank .blank .blank .arrow .blank .arrow .blank .blank .back .blank (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .blank (hn.2.2.2.2.1.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .blank .blank .blank .arrow .blank .back .back (move0 s .blank .blank .blank .arrow .blank .arrow .blank .blank .back .back (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .back (hn.2.2.2.2.1.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .blank .blank .blank .arrow .blank .back .arrow (move0 s .blank .blank .blank .arrow .blank .arrow .blank .blank .back .arrow (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .arrow (hn.2.2.2.2.1.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .blank .blank .blank .arrow .arrow .back .blank (move0 s .blank .blank .blank .arrow .blank .arrow .blank .arrow .back .blank (hn.2.2.2.2.2.1.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .arrow .blank .blank .blank .arrow .arrow .back .back (move0 s .blank .blank .blank .arrow .blank .arrow .blank .arrow .back .back (hn.2.2.2.2.2.1.2.2.2.2.2.1))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .arrow .blank .blank .blank .arrow .back .back .arrow (move0 s .blank .blank .blank .arrow .blank .arrow .blank .back .back .arrow (hn.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
  · exact fun _ => hn.2.2.2.2.2.2.1.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.1.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.1.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.1.1
  · exact fun _ => hn.2.2.2.2.2.2.2.1.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.1.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.1.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .arrow .blank .back .blank (move0 s .blank .blank .blank .arrow .blank .back .blank .blank .back .blank (move1 s .blank .blank .blank .arrow .blank .blank .back .back .blank .blank (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .blank (hn.2.2.2.2.1.2.2.2.2.1))))
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .arrow .blank .back .back (move0 s .blank .blank .blank .arrow .blank .back .blank .blank .back .back (move1 s .blank .blank .blank .arrow .blank .blank .back .back .blank .back (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .back .blank (hn.2.2.2.2.2.1.1))))
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .arrow .blank .back .arrow (move0 s .blank .blank .blank .arrow .blank .back .blank .blank .back .arrow (move1 s .blank .blank .blank .arrow .blank .blank .back .back .blank .arrow (move2 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .blank (hn.2.2.2.2.1.2.2.2.2.2.2.2.1))))
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .arrow .arrow .back .blank (move0 s .blank .blank .blank .arrow .blank .back .blank .arrow .back .blank (move1 s .blank .blank .blank .arrow .blank .arrow .back .back .blank .blank (hn.2.2.2.2.2.2.2.1.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .arrow .arrow .back .back (move0 s .blank .blank .blank .arrow .blank .back .blank .arrow .back .back (move1 s .blank .blank .blank .arrow .blank .arrow .back .back .blank .back (hn.2.2.2.2.2.2.2.1.2.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .arrow .back .back .blank (move0 s .blank .blank .blank .arrow .blank .back .blank .back .back .blank (hn.2.2.2.2.2.2.2.2.1.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .arrow .back .back .back (move0 s .blank .blank .blank .arrow .blank .back .blank .back .back .back (hn.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .arrow .back .back .arrow (move0 s .blank .blank .blank .arrow .blank .back .blank .back .back .arrow (hn.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .blank .blank .arrow .arrow .blank .back .arrow (move0 s .blank .blank .arrow .arrow .blank .back .blank .blank .back .arrow (move1 s .blank .blank .arrow .arrow .blank .blank .back .back .blank .arrow (move0 s .blank .blank .blank .back .blank .arrow .arrow .back .blank .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))))
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1

end Chc.Five
