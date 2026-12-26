import GraphMatroidApexCore.Four

namespace GraphMatroidApex
variable {R : Type*} [CommRing R]
def alternatingTotal (a b c d x y z w : Quad R) : R :=
  evenSum a b c d x y z w
  - evenSum a b d c x y z w
  - evenSum a c b d x y z w
  + evenSum a c d b x y z w
  + evenSum a d b c x y z w
  - evenSum a d c b x y z w
  - evenSum b a c d x y z w
  + evenSum b a d c x y z w
  + evenSum b c a d x y z w
  - evenSum b c d a x y z w
  - evenSum b d a c x y z w
  + evenSum b d c a x y z w
  + evenSum c a b d x y z w
  - evenSum c a d b x y z w
  - evenSum c b a d x y z w
  + evenSum c b d a x y z w
  + evenSum c d a b x y z w
  - evenSum c d b a x y z w
  - evenSum d a b c x y z w
  + evenSum d a c b x y z w
  + evenSum d b a c x y z w
  - evenSum d b c a x y z w
  - evenSum d c a b x y z w
  + evenSum d c b a x y z w

def shortTotal (a b c d x y z w : Quad R) : R :=
  evenSum a b c d x y z w
  + evenSum b a d c x y z w
  + evenSum c d a b x y z w
  + evenSum d c b a x y z w
  - evenSum b a c d x y z w
  - evenSum a b d c x y z w
  - evenSum c d b a x y z w
  - evenSum d c a b x y z w

def cosetTerms (a b c d : Quad R) : R :=
  a 0*b 1*c 2*d 3
  + a 1*b 0*c 3*d 2
  + a 2*b 3*c 0*d 1
  + a 3*b 2*c 1*d 0
  - a 1*b 0*c 2*d 3
  - a 0*b 1*c 3*d 2
  - a 2*b 3*c 1*d 0
  - a 3*b 2*c 0*d 1


set_option maxHeartbeats 4000000 in
theorem universalTwelve (a b c d x y z w : Quad R) :
    alternatingTotal a b c d x y z w = 12 * volume a b c d * volume x y z w := by
  simp only [alternatingTotal, evenIdentity]
  simp only [← add_mul, ← sub_mul]
  unfold volume weight
  ring

set_option maxHeartbeats 4000000 in
theorem universalEight (a b c d x y z w : Quad R) :
    shortTotal a b c d x y z w =
      (2 * volume a b c d + 6 * cosetTerms a b c d) * volume x y z w := by
  simp only [shortTotal, evenIdentity]
  simp only [← add_mul, ← sub_mul]
  unfold volume weight cosetTerms
  ring

theorem fourOdd {F : Type*} [Field F] (two : (2 : F) ≠ 0) (a b c d x y z w : Quad F)
    (first : volume a b c d ≠ 0) (last : volume x y z w ≠ 0) :
    alternatingTotal a b c d x y z w ≠ 0 ∨ shortTotal a b c d x y z w ≠ 0 := by
  rw [universalTwelve, universalEight]
  by_cases three : (3 : F) = 0
  · right
    rw [show (6 : F) = 2*3 by norm_num,three,mul_zero,zero_mul,add_zero]
    exact mul_ne_zero (mul_ne_zero two first) last
  left
  rw [show (12 : F) = 2*2*3 by norm_num]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two two) three) first) last

end GraphMatroidApex
