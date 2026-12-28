import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSym
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

set_option maxHeartbeats 1500000

theorem ext01 (s : Score) (hn : Negative s) : Extends s .blank .blank .blank .blank .blank .arrow := by
  intro d g i j
  cases d <;> cases g <;> cases i <;> cases j
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .blank (move2 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .arrow (hn.1.2.1))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .arrow (hn.1.2.2.1)
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .blank .back .blank .arrow (move3 s .blank .blank .blank .blank .blank .blank .blank .blank .back .back (hn.1.2.2.2.2.1))
  · exact fun _ => hn.1.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow (hn.1.2.2.2.2.2.1)
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .blank .back .blank .back (move3 s .blank .blank .blank .blank .blank .blank .blank .blank .back .arrow (move2 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .blank .back .arrow .arrow (move2 s .blank .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow (hn.1.2.2.2.2.2.1))
  · exact fun _ => hn.1.2.2.2.2.2.2.2.2.2
  · exact fun _ => hn.2.1.1
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .arrow .blank .blank .arrow .arrow (move1 s .blank .blank .blank .blank .blank .blank .arrow .arrow .blank .arrow (hn.2.1.1))
  · exact fun _ => hn.2.1.2.1
  · exact fun _ => hn.2.1.2.2.1
  · exact fun _ => hn.2.1.2.2.2.1
  · exact fun _ => hn.2.1.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.1.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .back .blank .blank .arrow .blank (move1 s .blank .blank .blank .blank .blank .blank .arrow .back .blank .blank (move2 s .blank .blank .blank .blank .blank .blank .arrow .arrow .blank .blank (hn.1.2.2.2.2.2.2.2.2.2)))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .back .blank .blank .arrow .back (move1 s .blank .blank .blank .blank .blank .blank .arrow .back .blank .back (move2 s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .blank (hn.2.1.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .back .blank .blank .arrow .arrow (move1 s .blank .blank .blank .blank .blank .blank .arrow .back .blank .arrow (move2 s .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow .blank (hn.2.1.2.1)))
  · exact fun _ => hn.2.1.2.2.2.2.2.2.2.1
  · exact fun _ => hn.2.1.2.2.2.2.2.2.2.2.1
  · exact fun _ => hn.2.1.2.2.2.2.2.2.2.2.2
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .back .back .blank .back (move3 s .blank .blank .blank .blank .blank .back .blank .blank .back .arrow (move1 s .blank .blank .blank .blank .blank .blank .back .back .blank .arrow (move2 s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .blank (hn.2.1.2.2.2.2.2.2.2.1))))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.1.1
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .arrow .blank .blank (hn.1.2.2.2.2.2.2.2.2.2)
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .arrow .blank .arrow (hn.2.1.1)
  · exact fun _ => move3 s .blank .blank .arrow .blank .blank .blank .blank .blank .arrow .arrow (move0 s .blank .blank .blank .blank .blank .arrow .blank .blank .arrow .arrow (move1 s .blank .blank .blank .blank .blank .blank .arrow .arrow .blank .arrow (hn.2.1.1)))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow .blank (hn.2.1.2.1)
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow .arrow (hn.2.1.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow .back (hn.2.1.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .blank (hn.2.1.2.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .back (hn.2.1.2.2.2.2.2.1)
  · exact fun _ => hn.2.2.2.1.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.1.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.1.2.2.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.1.2.2.2.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.1.1
  · exact fun _ => hn.2.2.2.2.1.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.1.2.2.1
  · exact fun _ => hn.2.2.2.2.1.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.1.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.1.2.2.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.1.2.2.2.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.1.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.1.2.1
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .blank .blank .arrow .blank (move0 s .blank .blank .blank .blank .blank .back .blank .blank .arrow .blank (move1 s .blank .blank .blank .blank .blank .blank .arrow .back .blank .blank (move2 s .blank .blank .blank .blank .blank .blank .arrow .arrow .blank .blank (hn.1.2.2.2.2.2.2.2.2.2))))
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .back .blank .blank .arrow .back (move1 s .blank .blank .blank .blank .blank .blank .arrow .back .blank .back (move2 s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .blank (hn.2.1.2.2.2.2.1))))
  · exact fun _ => move3 s .blank .blank .back .blank .blank .blank .blank .blank .arrow .arrow (move0 s .blank .blank .blank .blank .blank .back .blank .blank .arrow .arrow (move1 s .blank .blank .blank .blank .blank .blank .arrow .back .blank .arrow (move2 s .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow .blank (hn.2.1.2.1))))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .blank (hn.2.1.2.2.2.2.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .arrow (hn.2.1.2.2.2.2.2.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .back (hn.2.1.2.2.2.2.2.2.2.2.2)
  · exact fun _ => move2 s .blank .blank .blank .back .blank .blank .blank .back .blank .back (move3 s .blank .blank .back .blank .blank .blank .blank .blank .back .arrow (move0 s .blank .blank .blank .blank .blank .back .blank .blank .back .arrow (move1 s .blank .blank .blank .blank .blank .blank .back .back .blank .arrow (move2 s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .blank (hn.2.1.2.2.2.2.2.2.2.1)))))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .arrow .back .back (hn.2.2.1.1)
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .blank (hn.2.2.2.2.1.2.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .arrow (hn.2.2.2.2.1.2.2.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .back (hn.2.2.2.2.1.2.2.2.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .blank (hn.2.2.2.2.1.2.2.2.2.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .arrow (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .back (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.2)
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .arrow .back .blank (hn.2.2.2.2.2.1.1)
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .arrow .back .back (hn.2.2.2.2.2.1.2.1)
  · exact fun _ => move3 s .blank .blank .back .blank .blank .back .blank .blank .arrow .blank (move1 s .blank .blank .back .blank .blank .blank .arrow .back .blank .blank (move0 s .blank .blank .blank .arrow .blank .back .blank .back .blank .blank (hn.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .back .blank .blank .back .blank .blank .arrow .back (move1 s .blank .blank .back .blank .blank .blank .arrow .back .blank .back (move0 s .blank .blank .blank .arrow .blank .back .blank .back .blank .back (hn.2.2.2.2.2.2.2.2.1.1)))
  · exact fun _ => move3 s .blank .blank .back .blank .blank .back .blank .blank .arrow .arrow (move1 s .blank .blank .back .blank .blank .blank .arrow .back .blank .arrow (move0 s .blank .blank .blank .arrow .blank .back .blank .back .blank .arrow (hn.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)))
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1

end Chc.Five
