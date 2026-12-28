import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSym
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

set_option maxHeartbeats 1500000

theorem ext12 (s : Score) (hn : Negative s) : Extends s .blank .blank .arrow .arrow .arrow .arrow := by
  intro d g i j
  cases d <;> cases g <;> cases i <;> cases j
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .arrow .blank .arrow .blank (move2 s .blank .blank .blank .arrow .blank .arrow .arrow .blank .blank .arrow (move1 s .blank .blank .blank .arrow .blank .blank .blank .arrow .arrow .arrow (move0 s .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow .arrow (hn.2.1.2.2.1))))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .arrow .blank .arrow .back (move2 s .blank .blank .blank .arrow .blank .arrow .arrow .blank .back .arrow (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .arrow (hn.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .arrow .blank .arrow .arrow (move2 s .blank .blank .blank .arrow .blank .arrow .arrow .blank .arrow .arrow (move1 s .blank .blank .blank .arrow .blank .blank .arrow .arrow .arrow .arrow (hn.2.2.2.1.2.2.2.2.2.2.2.2.2)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .arrow .arrow .arrow .blank (move2 s .blank .blank .blank .arrow .blank .arrow .arrow .back .blank .arrow (hn.2.2.2.2.2.2.1.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .arrow .arrow .arrow .back (move2 s .blank .blank .blank .arrow .blank .arrow .arrow .back .back .arrow (hn.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .arrow .arrow .arrow .arrow (move2 s .blank .blank .blank .arrow .blank .arrow .arrow .back .arrow .arrow (hn.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .arrow .back .arrow .blank (move2 s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .blank .arrow (move1 s .blank .blank .blank .arrow .blank .arrow .blank .arrow .arrow .arrow (hn.2.2.2.2.2.1.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .arrow .back .arrow .arrow (move2 s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .arrow .arrow (hn.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .arrow .blank .arrow .blank (move1 s .blank .blank .blank .arrow .back .blank .arrow .arrow .arrow .blank (move2 s .blank .blank .blank .arrow .blank .back .arrow .back .blank .arrow (move1 s .blank .blank .blank .arrow .blank .back .blank .back .arrow .arrow (hn.2.2.2.2.2.2.2.2.1.2.2.1))))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .arrow .blank .arrow .back (move1 s .blank .blank .blank .arrow .back .blank .arrow .arrow .arrow .back (move2 s .blank .blank .blank .arrow .blank .back .arrow .back .back .arrow (hn.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .arrow .blank .arrow .arrow (move1 s .blank .blank .blank .arrow .back .blank .arrow .arrow .arrow .arrow (move2 s .blank .blank .blank .arrow .blank .back .arrow .back .arrow .arrow (hn.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .back (hn.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .arrow .back .arrow .blank (move2 s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .arrow (hn.2.2.2.2.2.2.2.2.2.2.1.2.2.1))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .arrow .back .arrow .arrow (move2 s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
  · exact fun _ => move1 s .blank .blank .arrow .blank .back .arrow .blank .arrow .back .blank (move2 s .blank .arrow .blank .blank .arrow .back .blank .back .blank .back (move3 s .blank .arrow .blank .blank .arrow .blank .back .blank .back .arrow (move2 s .blank .blank .arrow .blank .blank .arrow .back .blank .arrow .back (move1 s .blank .blank .arrow .blank .blank .blank .arrow .arrow .back .back (move0 s .blank .blank .blank .arrow .blank .arrow .blank .arrow .back .back (hn.2.2.2.2.2.1.2.2.2.2.2.1))))))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .back .arrow .blank .arrow .arrow (move1 s .blank .blank .blank .arrow .back .blank .arrow .back .arrow .arrow (move2 s .blank .blank .blank .arrow .blank .back .arrow .arrow .arrow .arrow (move1 s .blank .blank .blank .arrow .blank .arrow .arrow .back .arrow .arrow (hn.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .back .arrow .back .arrow .blank (move2 s .blank .blank .blank .arrow .back .arrow .arrow .arrow .blank .arrow (move1 s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .back .arrow .back .arrow .arrow (move2 s .blank .blank .blank .arrow .back .arrow .arrow .arrow .arrow .arrow (move1 s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
  · exact fun _ => move0 s .blank .arrow .arrow .blank .blank .arrow .arrow .arrow .blank .blank (move1 s .arrow .blank .arrow .blank .blank .arrow .blank .arrow .arrow .blank (move2 s .arrow .arrow .blank .blank .arrow .blank .blank .back .blank .arrow (move3 s .arrow .arrow .blank .blank .arrow .blank .blank .blank .back .back (move2 s .arrow .blank .arrow .blank .blank .arrow .blank .blank .back .back (move1 s .blank .arrow .arrow .blank .blank .blank .back .arrow .blank .back (move0 s .blank .blank .blank .back .arrow .arrow .blank .arrow .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))))))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .arrow .blank .arrow .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .arrow .blank .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .arrow .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .arrow .back .arrow .blank (move2 s .blank .arrow .blank .arrow .blank .arrow .arrow .arrow .blank .arrow (move0 s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .blank .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .arrow .back .arrow .arrow (move2 s .blank .arrow .blank .arrow .blank .arrow .arrow .arrow .arrow .arrow (move0 s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .arrow .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  · exact fun h => nomatch h.2.2.2.2.2.2
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact fun _ => move0 s .blank .arrow .arrow .blank .blank .arrow .back .arrow .blank .blank (move1 s .arrow .blank .arrow .blank .blank .arrow .blank .arrow .back .blank (move2 s .arrow .arrow .blank .blank .arrow .blank .blank .back .blank .back (move3 s .arrow .arrow .blank .blank .arrow .blank .blank .blank .back .arrow (move2 s .arrow .blank .arrow .blank .blank .arrow .blank .blank .arrow .back (move1 s .blank .arrow .arrow .blank .blank .blank .arrow .arrow .blank .back (move0 s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .blank .back (hn.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .arrow .blank .arrow .blank .arrow .arrow (move2 s .blank .back .blank .arrow .blank .arrow .arrow .blank .arrow .arrow (move0 s .blank .blank .arrow .arrow .back .blank .arrow .blank .arrow .arrow (move1 s .blank .blank .arrow .arrow .arrow .blank .arrow .blank .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2))))
  · exact fun _ => move2 s .blank .arrow .blank .back .arrow .arrow .blank .back .blank .arrow (move3 s .blank .arrow .back .blank .arrow .blank .arrow .blank .back .back (move2 s .blank .back .arrow .blank .blank .arrow .arrow .blank .back .back (move0 s .blank .blank .arrow .arrow .back .arrow .blank .blank .back .back (move1 s .blank .blank .arrow .arrow .arrow .blank .back .arrow .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move2 s .blank .arrow .blank .back .arrow .arrow .blank .back .back .arrow (move3 s .blank .arrow .back .blank .arrow .blank .arrow .back .back .back (move2 s .blank .back .arrow .blank .blank .arrow .arrow .arrow .back .back (move0 s .blank .blank .arrow .arrow .back .arrow .blank .arrow .back .back (move1 s .blank .blank .arrow .arrow .arrow .arrow .back .arrow .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))))
  · exact fun _ => move2 s .blank .arrow .blank .back .arrow .arrow .blank .back .blank .back (move3 s .blank .arrow .back .blank .arrow .blank .arrow .blank .back .arrow (move2 s .blank .back .arrow .blank .blank .arrow .arrow .blank .arrow .back (move0 s .blank .blank .arrow .arrow .back .arrow .blank .blank .arrow .back (move1 s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .arrow .blank .arrow .back .arrow .arrow (move2 s .blank .back .blank .arrow .blank .arrow .arrow .arrow .arrow .arrow (move0 s .blank .blank .arrow .arrow .back .blank .arrow .arrow .arrow .arrow (move1 s .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))))
  · exact fun _ => move1 s .blank .blank .arrow .back .back .arrow .blank .arrow .arrow .blank (move2 s .blank .arrow .blank .back .arrow .back .blank .back .blank .arrow (move3 s .blank .arrow .back .blank .arrow .blank .back .blank .back .back (move2 s .blank .back .arrow .blank .blank .arrow .back .blank .back .back (move0 s .blank .blank .arrow .back .back .arrow .blank .blank .back .back (move1 s .blank .blank .arrow .back .arrow .blank .back .arrow .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2))))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact fun _ => move1 s .blank .blank .arrow .back .back .arrow .blank .arrow .back .blank (move2 s .blank .arrow .blank .back .arrow .back .blank .back .blank .back (move3 s .blank .arrow .back .blank .arrow .blank .back .blank .back .arrow (move0 s .blank .arrow .blank .back .arrow .back .blank .blank .back .arrow (move1 s .arrow .blank .blank .back .back .blank .back .back .blank .arrow (move2 s .arrow .blank .blank .back .blank .back .back .arrow .arrow .blank (move1 s .blank .arrow .blank .back .blank .arrow .arrow .back .back .blank (move0 s .blank .blank .arrow .arrow .arrow .blank .back .back .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1))))))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move1 s .blank .blank .arrow .back .back .arrow .blank .arrow .back .back (move2 s .blank .arrow .blank .back .arrow .back .blank .back .back .back (move3 s .blank .arrow .back .blank .arrow .blank .back .back .back .arrow (move2 s .blank .back .arrow .blank .blank .arrow .back .arrow .arrow .back (move0 s .blank .blank .arrow .back .back .arrow .blank .arrow .arrow .back (move1 s .blank .blank .arrow .back .arrow .arrow .arrow .arrow .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))))))
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2

end Chc.Five
