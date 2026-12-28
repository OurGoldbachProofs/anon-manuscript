import CaccettaHaggkvistFlagAlgebraSystems.ChcScore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- Sum over all labelled orders. No division by a stabilizer. -/
def orbit (a b c d e f : Mark) : ℤ :=
  score a b c d e f +
  score a c b e d (rev f) +
  score b a c (rev d) f e +
  score b c a f (rev d) (rev e) +
  score c a b (rev e) (rev f) d +
  score c b a (rev f) (rev e) (rev d) +
  score (rev a) d e b c f +
  score (rev a) e d c b (rev f) +
  score d (rev a) e (rev b) f c +
  score d e (rev a) f (rev b) (rev c) +
  score e (rev a) d (rev c) (rev f) b +
  score e d (rev a) (rev f) (rev c) (rev b) +
  score (rev b) (rev d) f a c e +
  score (rev b) f (rev d) c a (rev e) +
  score (rev d) (rev b) f (rev a) e c +
  score (rev d) f (rev b) e (rev a) (rev c) +
  score f (rev b) (rev d) (rev c) (rev e) a +
  score f (rev d) (rev b) (rev e) (rev c) (rev a) +
  score (rev c) (rev e) (rev f) a b d +
  score (rev c) (rev f) (rev e) b a (rev d) +
  score (rev e) (rev c) (rev f) (rev a) d b +
  score (rev e) (rev f) (rev c) d (rev a) (rev b) +
  score (rev f) (rev c) (rev e) (rev b) (rev d) a +
  score (rev f) (rev e) (rev c) (rev d) (rev b) (rev a)

def Checked (a b c d e f : Mark) : Prop :=
  valid a b c d e f = true → orbit a b c d e f < 0

end Chc
