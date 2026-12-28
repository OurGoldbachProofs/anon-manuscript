import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSym
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

set_option maxHeartbeats 1500000

theorem ext14 (s : Score) (hn : Negative s) : Extends s .blank .blank .arrow .arrow .back .blank := by
  intro d g i j
  cases d <;> cases g <;> cases i <;> cases j
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .back .blank .blank .blank (move2 s .blank .blank .blank .arrow .blank .arrow .back .blank .blank .blank (move1 s .blank .blank .blank .arrow .blank .blank .blank .arrow .back .blank (move0 s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .blank (hn.2.1.2.2.2.2.1))))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .back .blank .blank .back (move2 s .blank .blank .blank .arrow .blank .arrow .back .blank .back .blank (move1 s .blank .blank .blank .arrow .blank .blank .back .arrow .back .blank (hn.2.2.2.2.2.1.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .back .blank .blank .arrow (move2 s .blank .blank .blank .arrow .blank .arrow .back .blank .arrow .blank (move1 s .blank .blank .blank .arrow .blank .blank .arrow .arrow .back .blank (hn.2.2.2.2.1.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .back .arrow .blank .blank (move2 s .blank .blank .blank .arrow .blank .arrow .back .back .blank .blank (hn.2.2.2.2.2.2.2.1.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .back .arrow .blank .back (move2 s .blank .blank .blank .arrow .blank .arrow .back .back .back .blank (hn.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .back .arrow .blank .arrow (move2 s .blank .blank .blank .arrow .blank .arrow .back .back .arrow .blank (hn.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .back .back .blank .blank (move2 s .blank .blank .blank .arrow .blank .arrow .back .arrow .blank .blank (move1 s .blank .blank .blank .arrow .blank .arrow .blank .arrow .back .blank (hn.2.2.2.2.2.1.2.2.2.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .back .back .blank .back (move2 s .blank .blank .blank .arrow .blank .arrow .back .arrow .back .blank (hn.2.2.2.2.2.2.2.1.2.1))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .blank .back .back .blank .arrow (move2 s .blank .blank .blank .arrow .blank .arrow .back .arrow .arrow .blank (move1 s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .back .blank (hn.2.2.2.2.2.2.1.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .back .blank .blank .blank (move1 s .blank .blank .blank .arrow .back .blank .blank .arrow .back .blank (move2 s .blank .blank .blank .arrow .blank .back .blank .back .blank .back (hn.2.2.2.2.2.2.2.2.1.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .back .blank .blank .back (move1 s .blank .blank .blank .arrow .back .blank .blank .arrow .back .back (move2 s .blank .blank .blank .arrow .blank .back .blank .back .back .back (hn.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .back .arrow .blank .blank (hn.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .back .arrow .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.1.1)
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .back .back .blank .blank (move2 s .blank .blank .blank .arrow .arrow .arrow .back .arrow .blank .blank (hn.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .arrow .back .back .blank .back (move2 s .blank .blank .blank .arrow .arrow .arrow .back .arrow .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.1.2.1))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move1 s .blank .blank .arrow .blank .back .blank .blank .back .back .blank (move2 s .blank .arrow .blank .blank .blank .back .blank .arrow .blank .back (move3 s .blank .arrow .blank .blank .blank .blank .back .blank .arrow .arrow (move2 s .blank .blank .arrow .blank .blank .blank .back .blank .arrow .arrow (move0 s .blank .blank .blank .back .blank .arrow .blank .blank .arrow .arrow (move1 s .blank .blank .blank .back .blank .blank .arrow .arrow .blank .arrow (move0 s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .arrow (hn.2.2.2.2.1.2.2.2.2.2.1)))))))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .back .back .blank .blank .back (move1 s .blank .blank .blank .arrow .back .blank .blank .back .back .back (move2 s .blank .blank .blank .arrow .blank .back .blank .arrow .back .back (move1 s .blank .blank .blank .arrow .blank .arrow .back .back .blank .back (hn.2.2.2.2.2.2.2.1.2.2.2.2.1))))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .back .back .blank .blank .arrow (move1 s .blank .blank .blank .arrow .back .blank .blank .back .back .arrow (move2 s .blank .blank .blank .arrow .blank .back .blank .arrow .arrow .back (move1 s .blank .blank .blank .arrow .blank .arrow .arrow .back .blank .back (hn.2.2.2.2.2.2.1.2.2.2.2.2.1))))
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .back .back .back .blank .blank (move2 s .blank .blank .blank .arrow .back .arrow .back .arrow .blank .blank (move1 s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .back .blank (hn.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .back .back .back .blank .back (move2 s .blank .blank .blank .arrow .back .arrow .back .arrow .back .blank (move1 s .blank .blank .blank .arrow .arrow .arrow .back .arrow .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.1.2.1)))
  · exact fun _ => move3 s .blank .blank .blank .arrow .arrow .back .back .back .blank .arrow (move2 s .blank .blank .blank .arrow .back .arrow .back .arrow .arrow .blank (move1 s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .back .blank (hn.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
  · exact fun _ => move0 s .blank .arrow .back .blank .blank .arrow .arrow .blank .blank .blank (move1 s .arrow .blank .back .blank .blank .blank .blank .arrow .arrow .blank (move2 s .arrow .back .blank .blank .blank .blank .blank .back .blank .arrow (move3 s .arrow .back .blank .blank .blank .blank .blank .blank .back .back (move0 s .back .blank .blank .blank .back .blank .blank .blank .back .back (move1 s .blank .back .blank .blank .arrow .blank .back .blank .blank .back (move2 s .blank .blank .back .blank .blank .arrow .back .blank .back .blank (move0 s .blank .blank .arrow .back .blank .back .blank .blank .back .blank (move1 s .blank .blank .arrow .back .blank .blank .back .back .blank .blank (move0 s .blank .blank .blank .back .blank .arrow .back .back .blank .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))))))))))
  · exact fun _ => move1 s .blank .blank .arrow .arrow .back .blank .blank .back .blank .arrow (move2 s .blank .arrow .blank .arrow .blank .back .blank .arrow .arrow .blank (move3 s .blank .arrow .arrow .blank .blank .blank .back .arrow .arrow .blank (move0 s .blank .blank .blank .back .arrow .arrow .blank .arrow .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2))))
  · exact fun _ => move1 s .blank .blank .arrow .arrow .back .blank .blank .back .blank .back (move2 s .blank .arrow .blank .arrow .blank .back .blank .arrow .back .blank (move3 s .blank .arrow .arrow .blank .blank .blank .back .back .arrow .blank (move2 s .blank .arrow .arrow .blank .blank .blank .back .arrow .blank .arrow (move0 s .blank .blank .blank .back .arrow .arrow .blank .arrow .blank .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))))
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .back .arrow .blank .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .back .arrow .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .back .arrow .blank .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .back .back .blank .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .back .back .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .blank .back .back .blank .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
  · exact fun _ => move1 s .blank .blank .arrow .arrow .back .blank .blank .back .arrow .blank (move2 s .blank .arrow .blank .arrow .blank .back .blank .arrow .blank .arrow (move3 s .blank .arrow .arrow .blank .blank .blank .back .blank .arrow .back (move0 s .blank .blank .blank .back .arrow .arrow .blank .blank .arrow .back (move1 s .blank .blank .blank .back .back .blank .arrow .arrow .blank .back (move2 s .blank .blank .blank .back .blank .back .arrow .back .back .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))))))
  · exact fun _ => move1 s .blank .blank .arrow .arrow .back .blank .blank .back .arrow .arrow (move2 s .blank .arrow .blank .arrow .blank .back .blank .arrow .arrow .arrow (move3 s .blank .arrow .arrow .blank .blank .blank .back .arrow .arrow .back (move0 s .blank .blank .blank .back .arrow .arrow .blank .arrow .arrow .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1))))
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .arrow .back .arrow .blank .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .arrow .back .arrow .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .arrow .back .back .blank .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
  · exact fun _ => move3 s .blank .blank .arrow .arrow .arrow .arrow .back .back .blank .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move1 s .blank .blank .arrow .arrow .back .blank .blank .back .back .blank (move2 s .blank .arrow .blank .arrow .blank .back .blank .arrow .blank .back (move3 s .blank .arrow .arrow .blank .blank .blank .back .blank .arrow .arrow (move0 s .blank .blank .blank .back .arrow .arrow .blank .blank .arrow .arrow (move1 s .blank .blank .blank .back .back .blank .arrow .arrow .blank .arrow (move2 s .blank .blank .blank .back .blank .back .arrow .back .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1))))))
  · exact fun _ => move1 s .blank .blank .arrow .arrow .back .blank .blank .back .back .arrow (move2 s .blank .arrow .blank .arrow .blank .back .blank .arrow .arrow .back (move3 s .blank .arrow .arrow .blank .blank .blank .back .arrow .arrow .arrow (move0 s .blank .blank .blank .back .arrow .arrow .blank .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1))))
  · exact fun _ => move1 s .blank .blank .arrow .arrow .back .blank .blank .back .back .back (move2 s .blank .arrow .blank .arrow .blank .back .blank .arrow .back .back (move3 s .blank .arrow .arrow .blank .blank .blank .back .back .arrow .arrow (move2 s .blank .arrow .arrow .blank .blank .blank .back .arrow .arrow .arrow (move0 s .blank .blank .blank .back .arrow .arrow .blank .arrow .arrow .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)))))
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  · exact fun _ => move0 s .blank .arrow .back .blank .blank .arrow .back .blank .blank .blank (move1 s .arrow .blank .back .blank .blank .blank .blank .arrow .back .blank (move2 s .arrow .back .blank .blank .blank .blank .blank .back .blank .back (move3 s .arrow .back .blank .blank .blank .blank .blank .blank .back .arrow (move0 s .back .blank .blank .blank .back .blank .blank .blank .back .arrow (move1 s .blank .back .blank .blank .arrow .blank .back .blank .blank .arrow (move2 s .blank .blank .back .blank .blank .arrow .back .blank .arrow .blank (move0 s .blank .blank .arrow .back .blank .back .blank .blank .arrow .blank (move1 s .blank .blank .arrow .back .blank .blank .arrow .back .blank .blank (move0 s .blank .blank .blank .arrow .blank .arrow .back .back .blank .blank (hn.2.2.2.2.2.2.2.1.2.2.2.1))))))))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move1 s .blank .blank .arrow .back .back .blank .blank .back .blank .back (move2 s .blank .arrow .blank .back .blank .back .blank .arrow .back .blank (move3 s .blank .arrow .back .blank .blank .blank .back .back .arrow .blank (move2 s .blank .back .arrow .blank .blank .blank .back .arrow .blank .arrow (move0 s .blank .blank .blank .back .back .arrow .blank .arrow .blank .arrow (move1 s .blank .blank .blank .back .arrow .arrow .blank .arrow .blank .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))))
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  · exact fun _ => move0 s .blank .arrow .back .blank .blank .arrow .back .blank .back .blank (move1 s .arrow .blank .back .blank .blank .blank .back .arrow .back .blank (move2 s .arrow .back .blank .blank .blank .blank .back .back .blank .back (move3 s .arrow .back .blank .blank .blank .back .blank .blank .back .arrow (move1 s .back .arrow .blank .blank .blank .blank .back .back .blank .arrow (move2 s .back .blank .arrow .blank .blank .blank .back .arrow .arrow .blank (move0 s .arrow .blank .blank .back .blank .arrow .blank .arrow .arrow .blank (move1 s .blank .arrow .blank .back .blank .arrow .arrow .arrow .blank .blank (move0 s .blank .blank .arrow .arrow .arrow .blank .back .arrow .blank .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)))))))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move3 s .blank .blank .back .arrow .arrow .blank .back .back .blank .arrow (move2 s .blank .back .blank .arrow .blank .arrow .back .arrow .arrow .blank (move0 s .blank .blank .arrow .back .back .blank .arrow .arrow .arrow .blank (move1 s .blank .blank .arrow .back .arrow .arrow .arrow .blank .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))))
  · exact fun _ => move1 s .blank .blank .arrow .back .back .blank .blank .back .arrow .blank (move2 s .blank .arrow .blank .back .blank .back .blank .arrow .blank .arrow (move3 s .blank .arrow .back .blank .blank .blank .back .blank .arrow .back (move0 s .blank .blank .blank .back .arrow .back .blank .blank .arrow .back (move1 s .blank .blank .blank .back .back .blank .arrow .back .blank .back (move2 s .blank .blank .blank .back .blank .back .arrow .arrow .back .blank (move1 s .blank .blank .blank .back .blank .arrow .back .back .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move1 s .blank .blank .arrow .back .back .blank .arrow .back .arrow .blank (move2 s .blank .arrow .blank .back .blank .back .arrow .arrow .blank .arrow (move3 s .blank .arrow .back .blank .blank .arrow .back .blank .arrow .back (move0 s .blank .blank .arrow .back .arrow .back .blank .blank .arrow .back (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.2.1
  · exact fun _ => move1 s .blank .blank .arrow .back .back .blank .blank .back .back .blank (move2 s .blank .arrow .blank .back .blank .back .blank .arrow .blank .back (move3 s .blank .arrow .back .blank .blank .blank .back .blank .arrow .arrow (move0 s .blank .blank .blank .back .arrow .back .blank .blank .arrow .arrow (move1 s .blank .blank .blank .back .back .blank .arrow .back .blank .arrow (move2 s .blank .blank .blank .back .blank .back .arrow .arrow .arrow .blank (move1 s .blank .blank .blank .back .blank .arrow .arrow .back .arrow .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => move1 s .blank .blank .arrow .back .back .blank .blank .back .back .back (move2 s .blank .arrow .blank .back .blank .back .blank .arrow .back .back (move3 s .blank .arrow .back .blank .blank .blank .back .back .arrow .arrow (move2 s .blank .back .arrow .blank .blank .blank .back .arrow .arrow .arrow (move0 s .blank .blank .blank .back .back .arrow .blank .arrow .arrow .arrow (move1 s .blank .blank .blank .back .arrow .arrow .arrow .arrow .blank .arrow (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))))))
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun h => nomatch h.2.2.2.1
  · exact fun h => nomatch h.2.2.2.2.1
  · exact fun _ => move0 s .blank .arrow .back .back .blank .arrow .back .blank .back .blank (move1 s .arrow .blank .back .back .blank .blank .back .arrow .back .blank (move2 s .arrow .back .blank .back .blank .blank .back .back .blank .back (move3 s .arrow .back .back .blank .blank .back .blank .blank .back .arrow (move0 s .back .blank .back .blank .back .back .blank .blank .back .arrow (move1 s .blank .back .back .blank .arrow .blank .back .back .blank .arrow (move2 s .blank .back .back .blank .blank .arrow .back .arrow .arrow .blank (move0 s .blank .blank .arrow .back .back .back .blank .arrow .arrow .blank (move1 s .blank .blank .arrow .back .arrow .arrow .arrow .back .blank .blank (hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)))))))))
  · exact fun h => nomatch h.2.2.2.1
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1

end Chc.Five
