import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSym
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

set_option maxHeartbeats 1500000

theorem ext00 (s : Score) (hn : Negative s) : Extends s .blank .blank .blank .blank .blank .blank := by
  intro d g i j
  cases d <;> cases g <;> cases i <;> cases j
  · exact fun _ => hn.1.1
  · exact fun _ => hn.1.2.1
  · exact fun _ => move3 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .arrow (hn.1.2.1)
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .arrow (hn.1.2.1)
  · exact fun _ => hn.1.2.2.1
  · exact fun _ => hn.1.2.2.2.1
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .back (move3 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .arrow (hn.1.2.1))
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1)
  · exact fun _ => hn.1.2.2.2.2.1
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .blank (move2 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .arrow (hn.1.2.1))
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .arrow (hn.1.2.2.1)
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1)
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .arrow (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .arrow (hn.1.2.2.1))
  · exact fun _ => hn.1.2.2.2.2.2.2.1
  · exact fun _ => hn.1.2.2.2.2.2.2.2.1
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1))
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1)
  · exact fun _ => hn.1.2.2.2.2.2.2.2.2.1
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .blank .blank .blank .back .blank (move2 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .back (move3 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .arrow (hn.1.2.1)))
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .blank .blank .blank .back .arrow (move2 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1))
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .blank .blank .blank .back .back (hn.1.2.2.2.2.1)
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .blank (move2 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1)))
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .arrow (move2 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1))
  · exact fun _ => move1 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1)
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .back .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .back .back (hn.1.2.2.2.2.1))
  · exact fun _ => move2 s .blank .blank .blank .blank .blank .blank .back .blank .arrow .back (move1 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1))
  · exact fun _ => hn.2.1.2.2.2.2.2.2.1
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .blank (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .blank (move2 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .arrow (hn.1.2.1)))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .arrow (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .arrow (hn.1.2.2.1))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1))
  · exact fun _ => move2 s .blank .blank .blank .arrow .blank .blank .blank .blank .blank .arrow (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .arrow (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .arrow (hn.1.2.2.1)))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .arrow (hn.1.2.2.2.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1)
  · exact fun _ => move2 s .blank .blank .blank .arrow .blank .blank .blank .blank .blank .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1)))
  · exact fun _ => move2 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1)
  · exact fun _ => move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .blank (move2 s .blank .blank .blank .arrow .blank .blank .blank .blank .blank .arrow (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .arrow (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .arrow (hn.1.2.2.1))))
  · exact fun _ => move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .arrow (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .arrow (hn.1.2.2.2.2.2.2.1))
  · exact fun _ => move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1))
  · exact fun _ => move2 s .blank .blank .blank .arrow .blank .blank .arrow .blank .blank .arrow (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .arrow (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .arrow (hn.1.2.2.2.2.2.2.1)))
  · exact fun _ => hn.2.2.2.1.2.2.1
  · exact fun _ => hn.2.2.2.1.2.2.2.1
  · exact fun _ => move2 s .blank .blank .blank .arrow .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1)))
  · exact fun _ => move2 s .blank .blank .blank .arrow .blank .blank .arrow .blank .arrow .back (hn.2.2.2.1.2.2.2.1)
  · exact fun _ => hn.2.2.2.1.2.2.2.2.1
  · exact fun _ => move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .back .blank (move2 s .blank .blank .blank .arrow .blank .blank .blank .blank .blank .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1))))
  · exact fun _ => move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .back .arrow (move2 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1)))
  · exact fun _ => move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .back .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1))
  · exact fun _ => move1 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .blank (move2 s .blank .blank .blank .arrow .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1))))
  · exact fun _ => move1 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .arrow (move2 s .blank .blank .blank .arrow .blank .blank .arrow .blank .arrow .back (hn.2.2.2.1.2.2.2.1))
  · exact fun _ => move1 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .back (hn.2.2.2.1.2.2.2.2.1)
  · exact fun _ => move2 s .blank .blank .blank .arrow .blank .blank .back .blank .blank .back (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .back .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1)))
  · exact fun _ => move2 s .blank .blank .blank .arrow .blank .blank .back .blank .arrow .back (move1 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .back (hn.2.2.2.1.2.2.2.2.1))
  · exact fun _ => hn.2.2.2.2.1.2.2.2.1
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .blank .blank .blank (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .back .blank (move2 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .back (move3 s .blank .blank .blank .blank .blank .blank .blank .blank .blank .arrow (hn.1.2.1))))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .blank .blank .arrow (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .back .arrow (move2 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1)))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .back .back (hn.1.2.2.2.2.1))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .blank .arrow .blank (move1 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .blank (move2 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1))))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .blank .arrow .arrow (move1 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .arrow (move2 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1)))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .blank .arrow .back (move1 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1))
  · exact fun _ => move2 s .blank .blank .blank .back .blank .blank .blank .blank .blank .back (move0 s .blank .blank .blank .blank .blank .blank .back .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .back .back (hn.1.2.2.2.2.1)))
  · exact fun _ => move2 s .blank .blank .blank .back .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .blank .back .blank .arrow .back (move1 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1)))
  · exact fun _ => move0 s .blank .blank .blank .blank .blank .blank .back .blank .back .back (hn.2.1.2.2.2.2.2.2.1)
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .blank .blank .blank (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .back .blank (move2 s .blank .blank .blank .arrow .blank .blank .blank .blank .blank .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back (hn.1.2.2.2.1)))))
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .blank .blank .arrow (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .back .arrow (move2 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1))))
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .blank .blank .back (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .back .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1)))
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .blank .arrow .blank (move1 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .blank (move2 s .blank .blank .blank .arrow .blank .blank .arrow .blank .blank .back (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back (hn.1.2.2.2.2.2.2.2.1)))))
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .blank .arrow .arrow (move1 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .arrow (move2 s .blank .blank .blank .arrow .blank .blank .arrow .blank .arrow .back (hn.2.2.2.1.2.2.2.1)))
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .blank .arrow .back (move1 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .back (hn.2.2.2.1.2.2.2.2.1))
  · exact fun _ => move2 s .blank .blank .blank .back .blank .blank .arrow .blank .blank .back (move0 s .blank .blank .blank .arrow .blank .blank .back .blank .blank .back (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .back .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1))))
  · exact fun _ => move2 s .blank .blank .blank .back .blank .blank .arrow .blank .arrow .back (move0 s .blank .blank .blank .arrow .blank .blank .back .blank .arrow .back (move1 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .back (hn.2.2.2.1.2.2.2.2.1)))
  · exact fun _ => move0 s .blank .blank .blank .arrow .blank .blank .back .blank .back .back (hn.2.2.2.2.1.2.2.2.1)
  · exact fun _ => move1 s .blank .blank .blank .back .blank .blank .blank .blank .back .blank (move2 s .blank .blank .blank .back .blank .blank .blank .blank .blank .back (move0 s .blank .blank .blank .blank .blank .blank .back .blank .blank .back (move1 s .blank .blank .blank .blank .blank .blank .blank .blank .back .back (hn.1.2.2.2.2.1))))
  · exact fun _ => move1 s .blank .blank .blank .back .blank .blank .blank .blank .back .arrow (move2 s .blank .blank .blank .back .blank .blank .blank .blank .arrow .back (move0 s .blank .blank .blank .blank .blank .blank .back .blank .arrow .back (move1 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1))))
  · exact fun _ => move1 s .blank .blank .blank .back .blank .blank .blank .blank .back .back (move0 s .blank .blank .blank .blank .blank .blank .back .blank .back .back (hn.2.1.2.2.2.2.2.2.1))
  · exact fun _ => move1 s .blank .blank .blank .back .blank .blank .arrow .blank .back .blank (move2 s .blank .blank .blank .back .blank .blank .arrow .blank .blank .back (move0 s .blank .blank .blank .arrow .blank .blank .back .blank .blank .back (move1 s .blank .blank .blank .arrow .blank .blank .blank .blank .back .back (move0 s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back (hn.1.2.2.2.2.2.2.2.2.1)))))
  · exact fun _ => move1 s .blank .blank .blank .back .blank .blank .arrow .blank .back .arrow (move2 s .blank .blank .blank .back .blank .blank .arrow .blank .arrow .back (move0 s .blank .blank .blank .arrow .blank .blank .back .blank .arrow .back (move1 s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .back (hn.2.2.2.1.2.2.2.2.1))))
  · exact fun _ => move1 s .blank .blank .blank .back .blank .blank .arrow .blank .back .back (move0 s .blank .blank .blank .arrow .blank .blank .back .blank .back .back (hn.2.2.2.2.1.2.2.2.1))
  · exact fun _ => move2 s .blank .blank .blank .back .blank .blank .back .blank .blank .back (move1 s .blank .blank .blank .back .blank .blank .blank .blank .back .back (move0 s .blank .blank .blank .blank .blank .blank .back .blank .back .back (hn.2.1.2.2.2.2.2.2.1)))
  · exact fun _ => move2 s .blank .blank .blank .back .blank .blank .back .blank .arrow .back (move1 s .blank .blank .blank .back .blank .blank .arrow .blank .back .back (move0 s .blank .blank .blank .arrow .blank .blank .back .blank .back .back (hn.2.2.2.2.1.2.2.2.1)))
  · exact fun _ => hn.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1

end Chc.Five
