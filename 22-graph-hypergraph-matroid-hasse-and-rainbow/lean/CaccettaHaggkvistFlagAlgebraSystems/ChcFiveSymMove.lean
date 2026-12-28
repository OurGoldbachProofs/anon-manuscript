import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem move0 (s : Score) (a b c d e f g h i j : Mark)
    (ht : orbit s a b c d e f g h i j < 0) :
    orbit s (rev a) e f g b c d h i j < 0 := by
  have he : orbit s (rev a) e f g b c d h i j = orbit s a b c d e f g h i j := by
    simp only [orbit, rev_rev]
    ac_rfl
  exact he.trans_lt ht

theorem move1 (s : Score) (a b c d e f g h i j : Mark)
    (ht : orbit s a b c d e f g h i j < 0) :
    orbit s b a c d (rev e) h i f g j < 0 := by
  have he : orbit s b a c d (rev e) h i f g j = orbit s a b c d e f g h i j := by
    simp only [orbit, rev_rev]
    ac_rfl
  exact he.trans_lt ht

theorem move2 (s : Score) (a b c d e f g h i j : Mark)
    (ht : orbit s a b c d e f g h i j < 0) :
    orbit s a c b d f e g (rev h) j i < 0 := by
  have he : orbit s a c b d f e g (rev h) j i = orbit s a b c d e f g h i j := by
    simp only [orbit, rev_rev]
    ac_rfl
  exact he.trans_lt ht

theorem move3 (s : Score) (a b c d e f g h i j : Mark)
    (ht : orbit s a b c d e f g h i j < 0) :
    orbit s a b d c e g f i h (rev j) < 0 := by
  have he : orbit s a b d c e g f i h (rev j) = orbit s a b c d e f g h i j := by
    simp only [orbit, rev_rev]
    ac_rfl
  exact he.trans_lt ht

end Chc.Five
