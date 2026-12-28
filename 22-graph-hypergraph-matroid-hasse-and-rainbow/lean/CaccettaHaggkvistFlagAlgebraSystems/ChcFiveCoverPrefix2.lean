import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover00
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover01
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover02
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover03
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover04
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover05
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover06
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover07
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover08
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover09
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover10
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover11
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover12
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover13
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover14
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover15
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover16
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover17
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover18
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover19
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover20
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover21
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover22
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover23
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover24
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover25
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover26
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover27
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover28
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover29
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover30
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCover31

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

set_option maxHeartbeats 1500000

theorem prefix200 (s : Score) (hn : Negative s) (e f h : Mark) :
    Extends s .back .blank .blank e f h := by
  cases e <;> cases f <;> cases h
  · exact lift0 s .arrow .blank .blank .blank .blank .blank (lift1 s .blank .arrow .blank .blank .blank .blank (lift2 s .blank .blank .arrow .blank .blank .blank (lift0 s .blank .blank .blank .blank .arrow .blank (lift1 s .blank .blank .blank .blank .blank .arrow (ext01 s hn)))))
  · exact lift0 s .arrow .blank .blank .blank .blank .arrow (lift1 s .blank .arrow .blank .blank .arrow .blank (lift0 s .blank .blank .arrow .arrow .blank .blank (ext09 s hn)))
  · exact lift2 s .back .blank .blank .blank .blank .arrow (lift0 s .arrow .blank .blank .blank .blank .arrow (lift1 s .blank .arrow .blank .blank .arrow .blank (lift0 s .blank .blank .arrow .arrow .blank .blank (ext09 s hn))))
  · exact lift1 s .blank .back .blank .blank .blank .arrow (lift2 s .blank .blank .back .blank .blank .back (lift0 s .blank .blank .blank .blank .back .back (ext04 s hn)))
  · exact lift0 s .arrow .blank .arrow .blank .blank .arrow (lift1 s .blank .arrow .arrow .blank .arrow .blank (lift0 s .blank .blank .arrow .arrow .arrow .blank (ext11 s hn)))
  · exact lift0 s .arrow .blank .arrow .blank .blank .back (lift1 s .blank .arrow .arrow .blank .back .blank (lift0 s .blank .blank .back .arrow .arrow .blank (ext17 s hn)))
  · exact lift1 s .blank .back .blank .blank .blank .back (lift2 s .blank .blank .back .blank .blank .arrow (lift0 s .blank .blank .blank .blank .back .arrow (lift1 s .blank .blank .blank .blank .arrow .back (ext03 s hn))))
  · exact lift0 s .arrow .blank .back .blank .blank .arrow (lift1 s .blank .arrow .back .blank .arrow .blank (lift0 s .blank .blank .arrow .arrow .back .blank (ext14 s hn)))
  · exact lift1 s .blank .back .blank .blank .back .back (lift2 s .blank .blank .back .back .blank .arrow (lift1 s .blank .blank .back .arrow .arrow .blank (ext17 s hn)))
  · exact lift1 s .blank .back .blank .back .blank .blank (lift2 s .blank .blank .back .blank .back .blank (lift1 s .blank .blank .back .blank .blank .back (lift0 s .blank .blank .blank .blank .back .back (ext04 s hn))))
  · exact lift2 s .back .blank .blank .blank .arrow .back (lift0 s .arrow .blank .arrow .blank .blank .back (lift1 s .blank .arrow .arrow .blank .back .blank (lift0 s .blank .blank .back .arrow .arrow .blank (ext17 s hn))))
  · exact lift2 s .back .blank .blank .blank .arrow .arrow (lift0 s .arrow .blank .arrow .blank .blank .arrow (lift1 s .blank .arrow .arrow .blank .arrow .blank (lift0 s .blank .blank .arrow .arrow .arrow .blank (ext11 s hn))))
  · exact lift1 s .blank .back .blank .back .blank .arrow (lift2 s .blank .blank .back .blank .back .back (ext16 s hn))
  · exact lift1 s .blank .back .blank .back .arrow .arrow (lift2 s .blank .blank .back .arrow .back .back (ext20 s hn))
  · exact lift1 s .blank .back .blank .back .back .arrow (lift2 s .blank .blank .back .back .back .back (lift1 s .blank .blank .back .arrow .back .back (ext20 s hn)))
  · exact lift1 s .blank .back .blank .back .blank .back (lift2 s .blank .blank .back .blank .back .arrow (lift1 s .blank .blank .back .blank .arrow .back (lift0 s .blank .blank .arrow .blank .back .back (ext08 s hn))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift1 s .blank .back .blank .back .back .back (lift2 s .blank .blank .back .back .back .arrow (lift1 s .blank .blank .back .arrow .arrow .back (ext19 s hn)))
  · exact lift1 s .blank .back .blank .arrow .blank .blank (lift2 s .blank .blank .back .blank .arrow .blank (lift0 s .blank .blank .arrow .blank .back .blank (lift1 s .blank .blank .arrow .blank .blank .back (lift0 s .blank .blank .blank .blank .arrow .back (ext03 s hn)))))
  · exact lift1 s .blank .back .blank .arrow .arrow .blank (lift2 s .blank .blank .back .arrow .arrow .blank (ext17 s hn))
  · exact lift2 s .back .blank .blank .blank .back .arrow (lift0 s .arrow .blank .back .blank .blank .arrow (lift1 s .blank .arrow .back .blank .arrow .blank (lift0 s .blank .blank .arrow .arrow .back .blank (ext14 s hn))))
  · exact lift1 s .blank .back .blank .arrow .blank .arrow (lift2 s .blank .blank .back .blank .arrow .back (lift0 s .blank .blank .arrow .blank .back .back (ext08 s hn)))
  · exact lift1 s .blank .back .blank .arrow .arrow .arrow (lift2 s .blank .blank .back .arrow .arrow .back (ext19 s hn))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift1 s .blank .back .blank .arrow .blank .back (lift2 s .blank .blank .back .blank .arrow .arrow (lift0 s .blank .blank .arrow .blank .back .arrow (lift1 s .blank .blank .arrow .blank .arrow .back (ext07 s hn))))
  · exact lift1 s .blank .back .blank .arrow .arrow .back (lift2 s .blank .blank .back .arrow .arrow .arrow (ext18 s hn))
  · exact lift1 s .blank .back .blank .arrow .back .back (lift2 s .blank .blank .back .back .arrow .arrow (lift1 s .blank .blank .back .arrow .arrow .arrow (ext18 s hn)))

theorem prefix201 (s : Score) (hn : Negative s) (e f h : Mark) :
    Extends s .back .blank .arrow e f h := by
  cases e <;> cases f <;> cases h
  · exact lift0 s .arrow .blank .blank .blank .arrow .blank (lift1 s .blank .arrow .blank .blank .blank .arrow (lift2 s .blank .blank .arrow .blank .blank .back (lift0 s .blank .blank .blank .blank .arrow .back (ext03 s hn))))
  · exact lift0 s .arrow .blank .blank .blank .arrow .arrow (lift1 s .blank .arrow .blank .blank .arrow .arrow (lift0 s .blank .blank .arrow .arrow .blank .arrow (ext10 s hn)))
  · exact lift0 s .arrow .blank .blank .blank .arrow .back (lift1 s .blank .arrow .blank .blank .back .arrow (lift2 s .blank .blank .arrow .back .blank .back (lift1 s .blank .blank .arrow .arrow .back .blank (ext14 s hn))))
  · exact lift0 s .arrow .blank .arrow .blank .arrow .blank (lift1 s .blank .arrow .arrow .blank .blank .arrow (lift0 s .blank .blank .blank .arrow .arrow .arrow (ext05 s hn)))
  · exact lift0 s .arrow .blank .arrow .blank .arrow .arrow (lift1 s .blank .arrow .arrow .blank .arrow .arrow (lift0 s .blank .blank .arrow .arrow .arrow .arrow (ext12 s hn)))
  · exact lift0 s .arrow .blank .arrow .blank .arrow .back (lift1 s .blank .arrow .arrow .blank .back .arrow (lift0 s .blank .blank .back .arrow .arrow .arrow (ext18 s hn)))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .arrow .blank .blank .arrow .blank (lift1 s .arrow .arrow .blank .blank .blank .arrow (lift2 s .arrow .blank .arrow .blank .blank .back (lift1 s .blank .arrow .arrow .blank .back .blank (lift0 s .blank .blank .back .arrow .arrow .blank (ext17 s hn)))))
  · exact lift2 s .back .arrow .blank .blank .arrow .back (lift0 s .arrow .blank .arrow .arrow .blank .back (lift1 s .blank .arrow .arrow .back .back .blank (ext25 s hn)))
  · exact lift0 s .arrow .arrow .blank .blank .arrow .back (lift1 s .arrow .arrow .blank .blank .back .arrow (lift2 s .arrow .blank .arrow .back .blank .back (lift1 s .blank .arrow .arrow .arrow .back .blank (ext23 s hn))))
  · exact lift1 s .blank .back .arrow .back .blank .arrow (lift2 s .blank .arrow .back .blank .back .back (lift0 s .blank .blank .back .arrow .back .back (ext20 s hn)))
  · exact lift1 s .blank .back .arrow .back .arrow .arrow (lift2 s .blank .arrow .back .arrow .back .back (ext27 s hn))
  · exact lift1 s .blank .back .arrow .back .back .arrow (lift2 s .blank .arrow .back .back .back .back (ext29 s hn))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift1 s .blank .back .arrow .arrow .blank .blank (lift2 s .blank .arrow .back .blank .arrow .blank (lift0 s .blank .blank .arrow .arrow .back .blank (ext14 s hn)))
  · exact lift1 s .blank .back .arrow .arrow .arrow .blank (lift2 s .blank .arrow .back .arrow .arrow .blank (lift0 s .blank .arrow .arrow .arrow .back .blank (ext23 s hn)))
  · exact lift1 s .blank .back .arrow .arrow .back .blank (lift0 s .blank .arrow .back .back .arrow .blank (ext28 s hn))
  · exact lift1 s .blank .back .arrow .arrow .blank .arrow (lift2 s .blank .arrow .back .blank .arrow .back (lift0 s .blank .blank .arrow .arrow .back .back (ext15 s hn)))
  · exact lift1 s .blank .back .arrow .arrow .arrow .arrow (lift2 s .blank .arrow .back .arrow .arrow .back (lift0 s .blank .arrow .arrow .arrow .back .back (ext24 s hn)))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1

theorem prefix202 (s : Score) (hn : Negative s) (e f h : Mark) :
    Extends s .back .blank .back e f h := by
  cases e <;> cases f <;> cases h
  · exact lift0 s .arrow .blank .blank .blank .back .blank (lift1 s .blank .arrow .blank .blank .blank .back (lift2 s .blank .blank .arrow .blank .blank .arrow (lift0 s .blank .blank .blank .blank .arrow .arrow (ext02 s hn))))
  · exact lift0 s .arrow .blank .blank .blank .back .arrow (lift1 s .blank .arrow .blank .blank .arrow .back (lift2 s .blank .blank .arrow .arrow .blank .arrow (ext10 s hn)))
  · exact lift0 s .arrow .blank .blank .blank .back .back (lift1 s .blank .arrow .blank .blank .back .back (lift2 s .blank .blank .arrow .back .blank .arrow (lift1 s .blank .blank .arrow .arrow .arrow .blank (ext11 s hn))))
  · exact lift0 s .arrow .blank .arrow .blank .back .blank (lift1 s .blank .arrow .arrow .blank .blank .back (lift2 s .blank .arrow .arrow .blank .blank .arrow (lift0 s .blank .blank .blank .arrow .arrow .arrow (ext05 s hn))))
  · exact lift0 s .arrow .blank .arrow .blank .back .arrow (lift1 s .blank .arrow .arrow .blank .arrow .back (lift0 s .blank .blank .arrow .arrow .arrow .back (ext13 s hn)))
  · exact lift0 s .arrow .blank .arrow .blank .back .back (lift1 s .blank .arrow .arrow .blank .back .back (lift0 s .blank .blank .back .arrow .arrow .back (ext19 s hn)))
  · exact lift0 s .arrow .blank .back .blank .back .blank (lift1 s .blank .arrow .back .blank .blank .back (lift2 s .blank .back .arrow .blank .blank .arrow (lift0 s .blank .blank .blank .back .arrow .arrow (lift1 s .blank .blank .blank .arrow .arrow .arrow (ext05 s hn)))))
  · exact lift0 s .arrow .blank .back .blank .back .arrow (lift1 s .blank .arrow .back .blank .arrow .back (lift0 s .blank .blank .arrow .arrow .back .back (ext15 s hn)))
  · exact lift0 s .arrow .blank .back .blank .back .back (lift1 s .blank .arrow .back .blank .back .back (lift0 s .blank .blank .back .arrow .back .back (ext20 s hn)))
  · exact lift0 s .arrow .arrow .blank .blank .back .blank (lift1 s .arrow .arrow .blank .blank .blank .back (lift2 s .arrow .blank .arrow .blank .blank .arrow (lift1 s .blank .arrow .arrow .blank .arrow .blank (lift0 s .blank .blank .arrow .arrow .arrow .blank (ext11 s hn)))))
  · exact lift2 s .back .back .blank .blank .arrow .back (lift0 s .arrow .blank .arrow .back .blank .back (lift1 s .blank .arrow .arrow .arrow .back .blank (ext23 s hn)))
  · exact lift2 s .back .back .blank .blank .arrow .arrow (lift0 s .arrow .blank .arrow .back .blank .arrow (lift1 s .blank .arrow .arrow .arrow .arrow .blank (ext21 s hn)))
  · exact lift1 s .blank .back .back .back .blank .arrow (lift2 s .blank .back .back .blank .back .back (lift0 s .blank .blank .back .back .back .back (lift1 s .blank .blank .back .arrow .back .back (ext20 s hn))))
  · exact lift1 s .blank .back .back .back .arrow .arrow (lift2 s .blank .back .back .arrow .back .back (lift0 s .blank .arrow .back .back .back .back (ext29 s hn)))
  · exact lift1 s .blank .back .back .back .back .arrow (ext30 s hn)
  · exact lift1 s .blank .back .back .back .blank .back (lift2 s .blank .back .back .blank .back .arrow (lift0 s .blank .blank .back .back .back .arrow (lift1 s .blank .blank .back .arrow .arrow .back (ext19 s hn))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift1 s .blank .back .back .back .back .back (lift2 s .blank .back .back .back .back .arrow (ext30 s hn))
  · exact lift0 s .arrow .back .blank .blank .back .blank (lift1 s .back .arrow .blank .blank .blank .back (lift2 s .back .blank .arrow .blank .blank .arrow (lift0 s .arrow .blank .blank .blank .arrow .arrow (lift1 s .blank .arrow .blank .blank .arrow .arrow (lift0 s .blank .blank .arrow .arrow .blank .arrow (ext10 s hn))))))
  · exact lift1 s .blank .back .back .arrow .arrow .blank (lift0 s .blank .arrow .arrow .back .back .blank (ext25 s hn))
  · exact lift2 s .back .back .blank .blank .back .arrow (lift0 s .arrow .blank .back .back .blank .arrow (lift1 s .blank .arrow .back .arrow .arrow .blank (lift0 s .blank .arrow .arrow .arrow .back .blank (ext23 s hn))))
  · exact lift1 s .blank .back .back .arrow .blank .arrow (lift2 s .blank .back .back .blank .arrow .back (lift0 s .blank .blank .arrow .back .back .back (lift1 s .blank .blank .arrow .arrow .back .back (ext15 s hn))))
  · exact lift1 s .blank .back .back .arrow .arrow .arrow (lift0 s .blank .arrow .arrow .back .back .arrow (ext26 s hn))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift1 s .blank .back .back .arrow .blank .back (lift2 s .blank .back .back .blank .arrow .arrow (lift0 s .blank .blank .arrow .back .back .arrow (lift1 s .blank .blank .arrow .arrow .arrow .back (ext13 s hn))))
  · exact lift1 s .blank .back .back .arrow .arrow .back (lift2 s .blank .back .back .arrow .arrow .arrow (lift0 s .blank .arrow .arrow .back .back .arrow (ext26 s hn)))
  · exact lift1 s .blank .back .back .arrow .back .back (lift0 s .blank .arrow .back .back .back .back (ext29 s hn))

theorem prefix210 (s : Score) (hn : Negative s) (e f h : Mark) :
    Extends s .back .arrow .blank e f h := by
  cases e <;> cases f <;> cases h
  · exact lift0 s .arrow .blank .blank .arrow .blank .blank (lift1 s .blank .arrow .blank .back .blank .blank (lift2 s .blank .blank .arrow .blank .back .blank (lift1 s .blank .blank .arrow .blank .blank .back (lift0 s .blank .blank .blank .blank .arrow .back (ext03 s hn)))))
  · exact lift0 s .arrow .blank .blank .arrow .blank .arrow (lift1 s .blank .arrow .blank .back .arrow .blank (lift2 s .blank .blank .arrow .arrow .back .blank (ext14 s hn)))
  · exact lift2 s .back .blank .arrow .blank .blank .arrow (lift0 s .arrow .blank .blank .blank .arrow .arrow (lift1 s .blank .arrow .blank .blank .arrow .arrow (lift0 s .blank .blank .arrow .arrow .blank .arrow (ext10 s hn))))
  · exact lift0 s .arrow .blank .arrow .arrow .blank .blank (lift1 s .blank .arrow .arrow .back .blank .blank (lift2 s .blank .arrow .arrow .blank .back .blank (lift0 s .blank .blank .back .arrow .arrow .blank (ext17 s hn))))
  · exact lift0 s .arrow .blank .arrow .arrow .blank .arrow (lift1 s .blank .arrow .arrow .back .arrow .blank (lift2 s .blank .arrow .arrow .arrow .back .blank (ext23 s hn)))
  · exact lift0 s .arrow .blank .arrow .arrow .blank .back (lift1 s .blank .arrow .arrow .back .back .blank (ext25 s hn))
  · exact lift1 s .arrow .back .blank .blank .blank .back (lift2 s .arrow .blank .back .blank .blank .arrow (lift1 s .blank .arrow .back .blank .arrow .blank (lift0 s .blank .blank .arrow .arrow .back .blank (ext14 s hn))))
  · exact lift0 s .arrow .blank .back .arrow .blank .arrow (lift1 s .blank .arrow .back .back .arrow .blank (ext28 s hn))
  · exact lift1 s .arrow .back .blank .blank .back .back (lift2 s .arrow .blank .back .back .blank .arrow (lift1 s .blank .arrow .back .arrow .arrow .blank (lift0 s .blank .arrow .arrow .arrow .back .blank (ext23 s hn))))
  · exact lift2 s .back .blank .arrow .blank .arrow .blank (lift0 s .arrow .blank .arrow .blank .arrow .blank (lift1 s .blank .arrow .arrow .blank .blank .arrow (lift0 s .blank .blank .blank .arrow .arrow .arrow (ext05 s hn))))
  · exact lift2 s .back .blank .arrow .blank .arrow .back (lift0 s .arrow .blank .arrow .blank .arrow .back (lift1 s .blank .arrow .arrow .blank .back .arrow (lift0 s .blank .blank .back .arrow .arrow .arrow (ext18 s hn))))
  · exact lift2 s .back .blank .arrow .blank .arrow .arrow (lift0 s .arrow .blank .arrow .blank .arrow .arrow (lift1 s .blank .arrow .arrow .blank .arrow .arrow (lift0 s .blank .blank .arrow .arrow .arrow .arrow (ext12 s hn))))
  · exact lift1 s .arrow .back .blank .back .blank .arrow (lift2 s .arrow .blank .back .blank .back .back (lift1 s .blank .arrow .back .blank .back .back (lift0 s .blank .blank .back .arrow .back .back (ext20 s hn))))
  · exact lift1 s .arrow .back .blank .back .arrow .arrow (lift2 s .arrow .blank .back .arrow .back .back (lift1 s .blank .arrow .back .back .back .back (ext29 s hn)))
  · exact lift1 s .arrow .back .blank .back .back .arrow (lift2 s .arrow .blank .back .back .back .back (lift1 s .blank .arrow .back .arrow .back .back (ext27 s hn)))
  · exact lift1 s .arrow .back .blank .back .blank .back (lift2 s .arrow .blank .back .blank .back .arrow (lift1 s .blank .arrow .back .blank .arrow .back (lift0 s .blank .blank .arrow .arrow .back .back (ext15 s hn))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift1 s .arrow .back .blank .back .back .back (lift2 s .arrow .blank .back .back .back .arrow (lift1 s .blank .arrow .back .arrow .arrow .back (lift0 s .blank .arrow .arrow .arrow .back .back (ext24 s hn))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1

theorem prefix211 (s : Score) (hn : Negative s) (e f h : Mark) :
    Extends s .back .arrow .arrow e f h := by
  cases e <;> cases f <;> cases h
  · exact lift0 s .arrow .blank .blank .arrow .arrow .blank (lift1 s .blank .arrow .blank .back .blank .arrow (lift2 s .blank .blank .arrow .blank .back .back (ext08 s hn)))
  · exact lift0 s .arrow .blank .blank .arrow .arrow .arrow (lift1 s .blank .arrow .blank .back .arrow .arrow (lift2 s .blank .blank .arrow .arrow .back .back (ext15 s hn)))
  · exact lift0 s .arrow .blank .blank .arrow .arrow .back (lift1 s .blank .arrow .blank .back .back .arrow (lift2 s .blank .blank .arrow .back .back .back (lift1 s .blank .blank .arrow .arrow .back .back (ext15 s hn))))
  · exact lift0 s .arrow .blank .arrow .arrow .arrow .blank (lift1 s .blank .arrow .arrow .back .blank .arrow (lift2 s .blank .arrow .arrow .blank .back .back (lift0 s .blank .blank .back .arrow .arrow .back (ext19 s hn))))
  · exact lift0 s .arrow .blank .arrow .arrow .arrow .arrow (lift1 s .blank .arrow .arrow .back .arrow .arrow (lift2 s .blank .arrow .arrow .arrow .back .back (ext24 s hn)))
  · exact lift0 s .arrow .blank .arrow .arrow .arrow .back (lift1 s .blank .arrow .arrow .back .back .arrow (ext26 s hn))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .arrow .blank .arrow .arrow .blank (lift1 s .arrow .arrow .blank .back .blank .arrow (lift2 s .arrow .blank .arrow .blank .back .back (lift1 s .blank .arrow .arrow .blank .back .back (lift0 s .blank .blank .back .arrow .arrow .back (ext19 s hn)))))
  · exact lift2 s .back .arrow .arrow .blank .arrow .back (lift0 s .arrow .blank .arrow .arrow .arrow .back (lift1 s .blank .arrow .arrow .back .back .arrow (ext26 s hn)))
  · exact lift0 s .arrow .arrow .blank .arrow .arrow .back (lift1 s .arrow .arrow .blank .back .back .arrow (lift2 s .arrow .blank .arrow .back .back .back (lift1 s .blank .arrow .arrow .arrow .back .back (ext24 s hn))))
  · exact lift0 s .arrow .arrow .arrow .arrow .arrow .blank (lift1 s .arrow .arrow .arrow .back .blank .arrow (lift2 s .arrow .arrow .arrow .blank .back .back (lift0 s .back .blank .back .arrow .arrow .back (lift1 s .blank .back .back .back .back .arrow (ext30 s hn)))))
  · exact lift0 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn)
  · exact lift2 s .back .arrow .arrow .arrow .arrow .arrow (lift0 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1

theorem prefix212 (s : Score) (hn : Negative s) (e f h : Mark) :
    Extends s .back .arrow .back e f h := by
  cases e <;> cases f <;> cases h
  · exact lift0 s .arrow .blank .blank .arrow .back .blank (lift1 s .blank .arrow .blank .back .blank .back (lift2 s .blank .blank .arrow .blank .back .arrow (lift1 s .blank .blank .arrow .blank .arrow .back (ext07 s hn))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .blank .blank .arrow .back .back (lift1 s .blank .arrow .blank .back .back .back (lift2 s .blank .blank .arrow .back .back .arrow (lift1 s .blank .blank .arrow .arrow .arrow .back (ext13 s hn))))
  · exact lift0 s .arrow .blank .arrow .arrow .back .blank (lift1 s .blank .arrow .arrow .back .blank .back (lift2 s .blank .arrow .arrow .blank .back .arrow (lift0 s .blank .blank .back .arrow .arrow .arrow (ext18 s hn))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .blank .arrow .arrow .back .back (lift1 s .blank .arrow .arrow .back .back .back (lift2 s .blank .arrow .arrow .back .back .arrow (ext26 s hn)))
  · exact lift0 s .arrow .blank .back .arrow .back .blank (lift1 s .blank .arrow .back .back .blank .back (lift2 s .blank .back .arrow .blank .back .arrow (lift0 s .blank .blank .back .back .arrow .arrow (lift1 s .blank .blank .back .arrow .arrow .arrow (ext18 s hn)))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .blank .back .arrow .back .back (lift1 s .blank .arrow .back .back .back .back (ext29 s hn))
  · exact lift0 s .arrow .arrow .blank .arrow .back .blank (lift1 s .arrow .arrow .blank .back .blank .back (lift2 s .arrow .blank .arrow .blank .back .arrow (lift1 s .blank .arrow .arrow .blank .arrow .back (lift0 s .blank .blank .arrow .arrow .arrow .back (ext13 s hn)))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift2 s .back .back .arrow .blank .arrow .arrow (lift0 s .arrow .blank .arrow .back .arrow .arrow (lift1 s .blank .arrow .arrow .arrow .arrow .arrow (ext22 s hn)))
  · exact lift1 s .arrow .back .back .back .blank .arrow (lift2 s .arrow .back .back .blank .back .back (lift0 s .back .blank .back .back .back .back (lift1 s .blank .back .back .arrow .back .back (lift0 s .blank .arrow .back .back .back .back (ext29 s hn)))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift2 s .back .back .arrow .arrow .arrow .arrow (lift0 s .arrow .arrow .arrow .back .arrow .arrow (lift1 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn)))
  · exact lift0 s .arrow .arrow .back .arrow .back .blank (lift1 s .arrow .arrow .back .back .blank .back (lift2 s .arrow .back .arrow .blank .back .arrow (lift0 s .back .blank .back .back .arrow .arrow (lift1 s .blank .back .back .arrow .arrow .arrow (lift0 s .blank .arrow .arrow .back .back .arrow (ext26 s hn))))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift2 s .back .back .arrow .back .arrow .arrow (lift0 s .arrow .back .arrow .back .arrow .arrow (lift1 s .back .arrow .arrow .arrow .arrow .arrow (lift0 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1

theorem prefix220 (s : Score) (hn : Negative s) (e f h : Mark) :
    Extends s .back .back .blank e f h := by
  cases e <;> cases f <;> cases h
  · exact lift0 s .arrow .blank .blank .back .blank .blank (lift1 s .blank .arrow .blank .arrow .blank .blank (lift2 s .blank .blank .arrow .blank .arrow .blank (lift1 s .blank .blank .arrow .blank .blank .arrow (lift0 s .blank .blank .blank .blank .arrow .arrow (ext02 s hn)))))
  · exact lift0 s .arrow .blank .blank .back .blank .arrow (lift1 s .blank .arrow .blank .arrow .arrow .blank (lift2 s .blank .blank .arrow .arrow .arrow .blank (ext11 s hn)))
  · exact lift0 s .arrow .blank .blank .back .blank .back (lift1 s .blank .arrow .blank .arrow .back .blank (lift2 s .blank .blank .arrow .back .arrow .blank (lift1 s .blank .blank .arrow .arrow .blank .arrow (ext10 s hn))))
  · exact lift0 s .arrow .blank .arrow .back .blank .blank (lift1 s .blank .arrow .arrow .arrow .blank .blank (lift2 s .blank .arrow .arrow .blank .arrow .blank (lift0 s .blank .blank .arrow .arrow .arrow .blank (ext11 s hn))))
  · exact lift0 s .arrow .blank .arrow .back .blank .arrow (lift1 s .blank .arrow .arrow .arrow .arrow .blank (ext21 s hn))
  · exact lift0 s .arrow .blank .arrow .back .blank .back (lift1 s .blank .arrow .arrow .arrow .back .blank (ext23 s hn))
  · exact lift0 s .arrow .blank .back .back .blank .blank (lift1 s .blank .arrow .back .arrow .blank .blank (lift2 s .blank .back .arrow .blank .arrow .blank (lift0 s .blank .blank .arrow .back .arrow .blank (lift1 s .blank .blank .arrow .arrow .blank .arrow (ext10 s hn)))))
  · exact lift0 s .arrow .blank .back .back .blank .arrow (lift1 s .blank .arrow .back .arrow .arrow .blank (lift0 s .blank .arrow .arrow .arrow .back .blank (ext23 s hn)))
  · exact lift2 s .back .blank .back .back .blank .arrow (lift1 s .blank .back .back .arrow .arrow .blank (lift0 s .blank .arrow .arrow .back .back .blank (ext25 s hn)))
  · exact lift0 s .arrow .arrow .blank .back .blank .blank (lift1 s .arrow .arrow .blank .arrow .blank .blank (lift2 s .arrow .blank .arrow .blank .arrow .blank (lift1 s .blank .arrow .arrow .blank .blank .arrow (lift0 s .blank .blank .blank .arrow .arrow .arrow (ext05 s hn)))))
  · exact lift2 s .back .blank .back .blank .arrow .back (lift0 s .arrow .blank .arrow .blank .back .back (lift1 s .blank .arrow .arrow .blank .back .back (lift0 s .blank .blank .back .arrow .arrow .back (ext19 s hn))))
  · exact lift2 s .back .blank .back .blank .arrow .arrow (lift0 s .arrow .blank .arrow .blank .back .arrow (lift1 s .blank .arrow .arrow .blank .arrow .back (lift0 s .blank .blank .arrow .arrow .arrow .back (ext13 s hn))))
  · exact lift1 s .back .back .blank .back .blank .arrow (lift2 s .back .blank .back .blank .back .back (lift0 s .arrow .blank .back .blank .back .back (lift1 s .blank .arrow .back .blank .back .back (lift0 s .blank .blank .back .arrow .back .back (ext20 s hn)))))
  · exact lift2 s .back .blank .back .arrow .arrow .back (lift1 s .blank .back .back .back .back .arrow (ext30 s hn))
  · exact lift1 s .back .back .blank .back .back .arrow (lift2 s .back .blank .back .back .back .back (lift1 s .blank .back .back .arrow .back .back (lift0 s .blank .arrow .back .back .back .back (ext29 s hn))))
  · exact lift1 s .back .back .blank .back .blank .back (lift2 s .back .blank .back .blank .back .arrow (lift0 s .arrow .blank .back .blank .back .arrow (lift1 s .blank .arrow .back .blank .arrow .back (lift0 s .blank .blank .arrow .arrow .back .back (ext15 s hn)))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift2 s .back .blank .back .back .arrow .arrow (lift1 s .blank .back .back .arrow .arrow .arrow (lift0 s .blank .arrow .arrow .back .back .arrow (ext26 s hn)))
  · exact lift0 s .arrow .back .blank .back .blank .blank (lift1 s .back .arrow .blank .arrow .blank .blank (lift2 s .back .blank .arrow .blank .arrow .blank (lift0 s .arrow .blank .arrow .blank .arrow .blank (lift1 s .blank .arrow .arrow .blank .blank .arrow (lift0 s .blank .blank .blank .arrow .arrow .arrow (ext05 s hn))))))
  · exact lift2 s .back .blank .back .blank .back .back (lift0 s .arrow .blank .back .blank .back .back (lift1 s .blank .arrow .back .blank .back .back (lift0 s .blank .blank .back .arrow .back .back (ext20 s hn))))
  · exact lift2 s .back .blank .back .blank .back .arrow (lift0 s .arrow .blank .back .blank .back .arrow (lift1 s .blank .arrow .back .blank .arrow .back (lift0 s .blank .blank .arrow .arrow .back .back (ext15 s hn))))
  · exact lift1 s .back .back .blank .arrow .blank .arrow (lift2 s .back .blank .back .blank .arrow .back (lift0 s .arrow .blank .arrow .blank .back .back (lift1 s .blank .arrow .arrow .blank .back .back (lift0 s .blank .blank .back .arrow .arrow .back (ext19 s hn)))))
  · exact lift1 s .back .back .blank .arrow .arrow .arrow (lift2 s .back .blank .back .arrow .arrow .back (lift1 s .blank .back .back .back .back .arrow (ext30 s hn)))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift1 s .back .back .blank .arrow .blank .back (lift2 s .back .blank .back .blank .arrow .arrow (lift0 s .arrow .blank .arrow .blank .back .arrow (lift1 s .blank .arrow .arrow .blank .arrow .back (lift0 s .blank .blank .arrow .arrow .arrow .back (ext13 s hn)))))
  · exact lift2 s .back .blank .back .back .back .back (lift1 s .blank .back .back .arrow .back .back (lift0 s .blank .arrow .back .back .back .back (ext29 s hn)))
  · exact lift1 s .back .back .blank .arrow .back .back (lift2 s .back .blank .back .back .arrow .arrow (lift1 s .blank .back .back .arrow .arrow .arrow (lift0 s .blank .arrow .arrow .back .back .arrow (ext26 s hn))))

theorem prefix221 (s : Score) (hn : Negative s) (e f h : Mark) :
    Extends s .back .back .arrow e f h := by
  cases e <;> cases f <;> cases h
  · exact lift0 s .arrow .blank .blank .back .arrow .blank (lift1 s .blank .arrow .blank .arrow .blank .arrow (lift2 s .blank .blank .arrow .blank .arrow .back (ext07 s hn)))
  · exact lift0 s .arrow .blank .blank .back .arrow .arrow (lift1 s .blank .arrow .blank .arrow .arrow .arrow (lift2 s .blank .blank .arrow .arrow .arrow .back (ext13 s hn)))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .blank .arrow .back .arrow .blank (lift1 s .blank .arrow .arrow .arrow .blank .arrow (lift2 s .blank .arrow .arrow .blank .arrow .back (lift0 s .blank .blank .arrow .arrow .arrow .back (ext13 s hn))))
  · exact lift0 s .arrow .blank .arrow .back .arrow .arrow (lift1 s .blank .arrow .arrow .arrow .arrow .arrow (ext22 s hn))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .arrow .blank .back .arrow .blank (lift1 s .arrow .arrow .blank .arrow .blank .arrow (lift2 s .arrow .blank .arrow .blank .arrow .back (lift1 s .blank .arrow .arrow .blank .back .arrow (lift0 s .blank .blank .back .arrow .arrow .arrow (ext18 s hn)))))
  · exact lift0 s .arrow .arrow .blank .back .arrow .arrow (lift1 s .arrow .arrow .blank .arrow .arrow .arrow (lift2 s .arrow .blank .arrow .arrow .arrow .back (lift1 s .blank .arrow .arrow .back .back .arrow (ext26 s hn))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift1 s .back .back .arrow .back .blank .arrow (lift2 s .back .arrow .back .blank .back .back (lift0 s .arrow .blank .back .arrow .back .back (lift1 s .blank .arrow .back .back .back .back (ext29 s hn))))
  · exact lift0 s .arrow .arrow .arrow .back .arrow .arrow (lift1 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .back .blank .back .arrow .blank (lift1 s .back .arrow .blank .arrow .blank .arrow (lift2 s .back .blank .arrow .blank .arrow .back (lift0 s .arrow .blank .arrow .blank .arrow .back (lift1 s .blank .arrow .arrow .blank .back .arrow (lift0 s .blank .blank .back .arrow .arrow .arrow (ext18 s hn))))))
  · exact lift2 s .back .arrow .back .blank .back .back (lift0 s .arrow .blank .back .arrow .back .back (lift1 s .blank .arrow .back .back .back .back (ext29 s hn)))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .back .arrow .back .arrow .blank (lift1 s .back .arrow .arrow .arrow .blank .arrow (lift2 s .back .arrow .arrow .blank .arrow .back (lift0 s .arrow .blank .arrow .arrow .arrow .back (lift1 s .blank .arrow .arrow .back .back .arrow (ext26 s hn)))))
  · exact lift0 s .arrow .back .arrow .back .arrow .arrow (lift1 s .back .arrow .arrow .arrow .arrow .arrow (lift0 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn)))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1
  · exact fun _ _ _ _ h => nomatch h.1

theorem prefix222 (s : Score) (hn : Negative s) (e f h : Mark) :
    Extends s .back .back .back e f h := by
  cases e <;> cases f <;> cases h
  · exact lift0 s .arrow .blank .blank .back .back .blank (lift1 s .blank .arrow .blank .arrow .blank .back (lift2 s .blank .blank .arrow .blank .arrow .arrow (ext06 s hn)))
  · exact lift0 s .arrow .blank .blank .back .back .arrow (lift1 s .blank .arrow .blank .arrow .arrow .back (lift2 s .blank .blank .arrow .arrow .arrow .arrow (ext12 s hn)))
  · exact lift0 s .arrow .blank .blank .back .back .back (lift1 s .blank .arrow .blank .arrow .back .back (lift2 s .blank .blank .arrow .back .arrow .arrow (lift1 s .blank .blank .arrow .arrow .arrow .arrow (ext12 s hn))))
  · exact lift0 s .arrow .blank .arrow .back .back .blank (lift1 s .blank .arrow .arrow .arrow .blank .back (lift2 s .blank .arrow .arrow .blank .arrow .arrow (lift0 s .blank .blank .arrow .arrow .arrow .arrow (ext12 s hn))))
  · exact lift0 s .arrow .blank .arrow .back .back .arrow (lift1 s .blank .arrow .arrow .arrow .arrow .back (lift2 s .blank .arrow .arrow .arrow .arrow .arrow (ext22 s hn)))
  · exact lift0 s .arrow .blank .arrow .back .back .back (lift1 s .blank .arrow .arrow .arrow .back .back (ext24 s hn))
  · exact lift0 s .arrow .blank .back .back .back .blank (lift1 s .blank .arrow .back .arrow .blank .back (lift2 s .blank .back .arrow .blank .arrow .arrow (lift0 s .blank .blank .arrow .back .arrow .arrow (lift1 s .blank .blank .arrow .arrow .arrow .arrow (ext12 s hn)))))
  · exact lift0 s .arrow .blank .back .back .back .arrow (lift1 s .blank .arrow .back .arrow .arrow .back (lift0 s .blank .arrow .arrow .arrow .back .back (ext24 s hn)))
  · exact lift0 s .arrow .blank .back .back .back .back (lift1 s .blank .arrow .back .arrow .back .back (ext27 s hn))
  · exact lift0 s .arrow .arrow .blank .back .back .blank (lift1 s .arrow .arrow .blank .arrow .blank .back (lift2 s .arrow .blank .arrow .blank .arrow .arrow (lift1 s .blank .arrow .arrow .blank .arrow .arrow (lift0 s .blank .blank .arrow .arrow .arrow .arrow (ext12 s hn)))))
  · exact lift2 s .back .back .back .blank .arrow .back (lift0 s .arrow .blank .arrow .back .back .back (lift1 s .blank .arrow .arrow .arrow .back .back (ext24 s hn)))
  · exact lift0 s .arrow .arrow .blank .back .back .back (lift1 s .arrow .arrow .blank .arrow .back .back (lift2 s .arrow .blank .arrow .back .arrow .arrow (lift1 s .blank .arrow .arrow .arrow .arrow .arrow (ext22 s hn))))
  · exact lift1 s .back .back .back .back .blank .arrow (lift2 s .back .back .back .blank .back .back (lift0 s .arrow .blank .back .back .back .back (lift1 s .blank .arrow .back .arrow .back .back (ext27 s hn))))
  · exact lift0 s .arrow .arrow .arrow .back .back .arrow (lift1 s .arrow .arrow .arrow .arrow .arrow .back (lift2 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn)))
  · exact lift0 s .arrow .arrow .arrow .back .back .back (lift1 s .arrow .arrow .arrow .arrow .back .back (lift2 s .arrow .arrow .arrow .back .arrow .arrow (lift1 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn))))
  · exact lift1 s .back .back .back .back .blank .back (lift2 s .back .back .back .blank .back .arrow (lift0 s .arrow .blank .back .back .back .arrow (lift1 s .blank .arrow .back .arrow .arrow .back (lift0 s .blank .arrow .arrow .arrow .back .back (ext24 s hn)))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .arrow .back .back .back .back (lift1 s .arrow .arrow .back .arrow .back .back (lift2 s .arrow .back .arrow .back .arrow .arrow (lift1 s .back .arrow .arrow .arrow .arrow .arrow (lift0 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn)))))
  · exact lift0 s .arrow .back .blank .back .back .blank (lift1 s .back .arrow .blank .arrow .blank .back (lift2 s .back .blank .arrow .blank .arrow .arrow (lift0 s .arrow .blank .arrow .blank .arrow .arrow (lift1 s .blank .arrow .arrow .blank .arrow .arrow (lift0 s .blank .blank .arrow .arrow .arrow .arrow (ext12 s hn))))))
  · exact lift2 s .back .back .back .blank .back .back (lift0 s .arrow .blank .back .back .back .back (lift1 s .blank .arrow .back .arrow .back .back (ext27 s hn)))
  · exact lift2 s .back .back .back .blank .back .arrow (lift0 s .arrow .blank .back .back .back .arrow (lift1 s .blank .arrow .back .arrow .arrow .back (lift0 s .blank .arrow .arrow .arrow .back .back (ext24 s hn))))
  · exact lift1 s .back .back .back .arrow .blank .arrow (lift2 s .back .back .back .blank .arrow .back (lift0 s .arrow .blank .arrow .back .back .back (lift1 s .blank .arrow .arrow .arrow .back .back (ext24 s hn))))
  · exact lift0 s .arrow .back .arrow .back .back .arrow (lift1 s .back .arrow .arrow .arrow .arrow .back (lift2 s .back .arrow .arrow .arrow .arrow .arrow (lift0 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn))))
  · exact fun _ _ _ _ h => nomatch h.1
  · exact lift0 s .arrow .back .back .back .back .blank (lift1 s .back .arrow .back .arrow .blank .back (lift2 s .back .back .arrow .blank .arrow .arrow (lift0 s .arrow .blank .arrow .back .arrow .arrow (lift1 s .blank .arrow .arrow .arrow .arrow .arrow (ext22 s hn)))))
  · exact lift0 s .arrow .back .back .back .back .arrow (lift1 s .back .arrow .back .arrow .arrow .back (lift2 s .back .back .arrow .arrow .arrow .arrow (lift0 s .arrow .arrow .arrow .back .arrow .arrow (lift1 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn)))))
  · exact lift0 s .arrow .back .back .back .back .back (lift1 s .back .arrow .back .arrow .back .back (lift2 s .back .back .arrow .back .arrow .arrow (lift0 s .arrow .back .arrow .back .arrow .arrow (lift1 s .back .arrow .arrow .arrow .arrow .arrow (lift0 s .arrow .arrow .arrow .arrow .arrow .arrow (ext31 s hn))))))

end Chc.Five
