import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five


abbrev Score := Mark → Mark → Mark → Mark → Mark → Mark → Mark → Mark → Mark → Mark → ℤ

/-- All label permutations, with stabilizer multiplicity. The ten arguments
are in lexicographic pair order. -/
def orbit (s : Score) (a b c d e f g h i j : Mark) : ℤ :=
    ((((((s a b c d e f g h i j +
    (s a b d c e g f i h (rev j) +
    s a c b d f e g (rev h) j i)) +
    ((s a c d b f g e j (rev h) (rev i) +
    s a d b c g e f (rev i) (rev j) h) +
    (s a d c b g f e (rev j) (rev i) (rev h) +
    s b a c d (rev e) h i f g j))) +
    (((s b a d c (rev e) i h g f (rev j) +
    s b c a d h (rev e) i (rev f) j g) +
    (s b c d a h i (rev e) j (rev f) (rev g) +
    s b d a c i (rev e) h (rev g) (rev j) f)) +
    ((s b d c a i h (rev e) (rev j) (rev g) (rev f) +
    s c a b d (rev f) (rev h) j e g i) +
    (s c a d b (rev f) j (rev h) g e (rev i) +
    s c b a d (rev h) (rev f) j (rev e) i g)))) +
    (((s c b d a (rev h) j (rev f) i (rev e) (rev g) +
    (s c d a b j (rev f) (rev h) (rev g) (rev i) e +
    s c d b a j (rev h) (rev f) (rev i) (rev g) (rev e))) +
    ((s d a b c (rev g) (rev i) (rev j) e f h +
    s d a c b (rev g) (rev j) (rev i) f e (rev h)) +
    (s d b a c (rev i) (rev g) (rev j) (rev e) h f +
    s d b c a (rev i) (rev j) (rev g) h (rev e) (rev f)))) +
    (((s d c a b (rev j) (rev g) (rev i) (rev f) (rev h) e +
    s d c b a (rev j) (rev i) (rev g) (rev h) (rev f) (rev e)) +
    (s (rev a) e f g b c d h i j +
    s (rev a) e g f b d c i h (rev j))) +
    ((s (rev a) f e g c b d (rev h) j i +
    s (rev a) f g e c d b j (rev h) (rev i)) +
    (s (rev a) g e f d b c (rev i) (rev j) h +
    s (rev a) g f e d c b (rev j) (rev i) (rev h)))))) +
    ((((s e (rev a) f g (rev b) h i c d j +
    (s e (rev a) g f (rev b) i h d c (rev j) +
    s e f (rev a) g h (rev b) i (rev c) j d)) +
    ((s e f g (rev a) h i (rev b) j (rev c) (rev d) +
    s e g (rev a) f i (rev b) h (rev d) (rev j) c) +
    (s e g f (rev a) i h (rev b) (rev j) (rev d) (rev c) +
    s f (rev a) e g (rev c) (rev h) j b d i))) +
    (((s f (rev a) g e (rev c) j (rev h) d b (rev i) +
    s f e (rev a) g (rev h) (rev c) j (rev b) i d) +
    (s f e g (rev a) (rev h) j (rev c) i (rev b) (rev d) +
    s f g (rev a) e j (rev c) (rev h) (rev d) (rev i) b)) +
    ((s f g e (rev a) j (rev h) (rev c) (rev i) (rev d) (rev b) +
    s g (rev a) e f (rev d) (rev i) (rev j) b c h) +
    (s g (rev a) f e (rev d) (rev j) (rev i) c b (rev h) +
    s g e (rev a) f (rev i) (rev d) (rev j) (rev b) h c)))) +
    (((s g e f (rev a) (rev i) (rev j) (rev d) h (rev b) (rev c) +
    (s g f (rev a) e (rev j) (rev d) (rev i) (rev c) (rev h) b +
    s g f e (rev a) (rev j) (rev i) (rev d) (rev h) (rev c) (rev b))) +
    ((s (rev b) (rev e) h i a c d f g j +
    s (rev b) (rev e) i h a d c g f (rev j)) +
    (s (rev b) h (rev e) i c a d (rev f) j g +
    s (rev b) h i (rev e) c d a j (rev f) (rev g)))) +
    (((s (rev b) i (rev e) h d a c (rev g) (rev j) f +
    s (rev b) i h (rev e) d c a (rev j) (rev g) (rev f)) +
    (s (rev e) (rev b) h i (rev a) f g c d j +
    s (rev e) (rev b) i h (rev a) g f d c (rev j))) +
    ((s (rev e) h (rev b) i f (rev a) g (rev c) j d +
    s (rev e) h i (rev b) f g (rev a) j (rev c) (rev d)) +
    (s (rev e) i (rev b) h g (rev a) f (rev d) (rev j) c +
    s (rev e) i h (rev b) g f (rev a) (rev j) (rev d) (rev c))))))) +
    (((((s h (rev b) (rev e) i (rev c) (rev f) j a d g +
    (s h (rev b) i (rev e) (rev c) j (rev f) d a (rev g) +
    s h (rev e) (rev b) i (rev f) (rev c) j (rev a) g d)) +
    ((s h (rev e) i (rev b) (rev f) j (rev c) g (rev a) (rev d) +
    s h i (rev b) (rev e) j (rev c) (rev f) (rev d) (rev g) a) +
    (s h i (rev e) (rev b) j (rev f) (rev c) (rev g) (rev d) (rev a) +
    s i (rev b) (rev e) h (rev d) (rev g) (rev j) a c f))) +
    (((s i (rev b) h (rev e) (rev d) (rev j) (rev g) c a (rev f) +
    s i (rev e) (rev b) h (rev g) (rev d) (rev j) (rev a) f c) +
    (s i (rev e) h (rev b) (rev g) (rev j) (rev d) f (rev a) (rev c) +
    s i h (rev b) (rev e) (rev j) (rev d) (rev g) (rev c) (rev f) a)) +
    ((s i h (rev e) (rev b) (rev j) (rev g) (rev d) (rev f) (rev c) (rev a) +
    s (rev c) (rev f) (rev h) j a b d e g i) +
    (s (rev c) (rev f) j (rev h) a d b g e (rev i) +
    s (rev c) (rev h) (rev f) j b a d (rev e) i g)))) +
    (((s (rev c) (rev h) j (rev f) b d a i (rev e) (rev g) +
    (s (rev c) j (rev f) (rev h) d a b (rev g) (rev i) e +
    s (rev c) j (rev h) (rev f) d b a (rev i) (rev g) (rev e))) +
    ((s (rev f) (rev c) (rev h) j (rev a) e g b d i +
    s (rev f) (rev c) j (rev h) (rev a) g e d b (rev i)) +
    (s (rev f) (rev h) (rev c) j e (rev a) g (rev b) i d +
    s (rev f) (rev h) j (rev c) e g (rev a) i (rev b) (rev d)))) +
    (((s (rev f) j (rev c) (rev h) g (rev a) e (rev d) (rev i) b +
    s (rev f) j (rev h) (rev c) g e (rev a) (rev i) (rev d) (rev b)) +
    (s (rev h) (rev c) (rev f) j (rev b) (rev e) i a d g +
    s (rev h) (rev c) j (rev f) (rev b) i (rev e) d a (rev g))) +
    ((s (rev h) (rev f) (rev c) j (rev e) (rev b) i (rev a) g d +
    s (rev h) (rev f) j (rev c) (rev e) i (rev b) g (rev a) (rev d)) +
    (s (rev h) j (rev c) (rev f) i (rev b) (rev e) (rev d) (rev g) a +
    s (rev h) j (rev f) (rev c) i (rev e) (rev b) (rev g) (rev d) (rev a)))))) +
    ((((s j (rev c) (rev f) (rev h) (rev d) (rev g) (rev i) a b e +
    (s j (rev c) (rev h) (rev f) (rev d) (rev i) (rev g) b a (rev e) +
    s j (rev f) (rev c) (rev h) (rev g) (rev d) (rev i) (rev a) e b)) +
    ((s j (rev f) (rev h) (rev c) (rev g) (rev i) (rev d) e (rev a) (rev b) +
    s j (rev h) (rev c) (rev f) (rev i) (rev d) (rev g) (rev b) (rev e) a) +
    (s j (rev h) (rev f) (rev c) (rev i) (rev g) (rev d) (rev e) (rev b) (rev a) +
    s (rev d) (rev g) (rev i) (rev j) a b c e f h))) +
    (((s (rev d) (rev g) (rev j) (rev i) a c b f e (rev h) +
    s (rev d) (rev i) (rev g) (rev j) b a c (rev e) h f) +
    (s (rev d) (rev i) (rev j) (rev g) b c a h (rev e) (rev f) +
    s (rev d) (rev j) (rev g) (rev i) c a b (rev f) (rev h) e)) +
    ((s (rev d) (rev j) (rev i) (rev g) c b a (rev h) (rev f) (rev e) +
    s (rev g) (rev d) (rev i) (rev j) (rev a) e f b c h) +
    (s (rev g) (rev d) (rev j) (rev i) (rev a) f e c b (rev h) +
    s (rev g) (rev i) (rev d) (rev j) e (rev a) f (rev b) h c)))) +
    (((s (rev g) (rev i) (rev j) (rev d) e f (rev a) h (rev b) (rev c) +
    (s (rev g) (rev j) (rev d) (rev i) f (rev a) e (rev c) (rev h) b +
    s (rev g) (rev j) (rev i) (rev d) f e (rev a) (rev h) (rev c) (rev b))) +
    ((s (rev i) (rev d) (rev g) (rev j) (rev b) (rev e) h a c f +
    s (rev i) (rev d) (rev j) (rev g) (rev b) h (rev e) c a (rev f)) +
    (s (rev i) (rev g) (rev d) (rev j) (rev e) (rev b) h (rev a) f c +
    s (rev i) (rev g) (rev j) (rev d) (rev e) h (rev b) f (rev a) (rev c)))) +
    (((s (rev i) (rev j) (rev d) (rev g) h (rev b) (rev e) (rev c) (rev f) a +
    s (rev i) (rev j) (rev g) (rev d) h (rev e) (rev b) (rev f) (rev c) (rev a)) +
    (s (rev j) (rev d) (rev g) (rev i) (rev c) (rev f) (rev h) a b e +
    s (rev j) (rev d) (rev i) (rev g) (rev c) (rev h) (rev f) b a (rev e))) +
    ((s (rev j) (rev g) (rev d) (rev i) (rev f) (rev c) (rev h) (rev a) e b +
    s (rev j) (rev g) (rev i) (rev d) (rev f) (rev h) (rev c) e (rev a) (rev b)) +
    (s (rev j) (rev i) (rev d) (rev g) (rev h) (rev c) (rev f) (rev b) (rev e) a +
    s (rev j) (rev i) (rev g) (rev d) (rev h) (rev f) (rev c) (rev e) (rev b) (rev a))))))))

end Chc.Five
