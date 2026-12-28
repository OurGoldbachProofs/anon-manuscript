import CaccettaHaggkvistFlagAlgebraSystems.ChcOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

theorem move0 (a b c d e f : Mark) (h : orbit a b c d e f < 0) :
    orbit (rev a) d e b c f < 0 := by
  have eq : orbit (rev a) d e b c f = orbit a b c d e f := by
    simp only [orbit, rev_rev]
    ac_rfl
  exact eq.trans_lt h

theorem move1 (a b c d e f : Mark) (h : orbit a b c d e f < 0) :
    orbit b a c (rev d) f e < 0 := by
  have eq : orbit b a c (rev d) f e = orbit a b c d e f := by
    simp only [orbit, rev_rev]
    ac_rfl
  exact eq.trans_lt h

theorem move2 (a b c d e f : Mark) (h : orbit a b c d e f < 0) :
    orbit a c b e d (rev f) < 0 := by
  have eq : orbit a c b e d (rev f) = orbit a b c d e f := by
    simp only [orbit, rev_rev]
    ac_rfl
  exact eq.trans_lt h

end Chc
