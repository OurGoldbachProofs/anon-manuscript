import Mathlib

namespace GraphMatroidApex
variable {R : Type*} [CommRing R]
abbrev Quad (R : Type*) := Fin 4 → R

def volume (a b c d : Quad R) : R :=
  a 0*b 1*c 2*d 3
  - a 0*b 1*c 3*d 2
  - a 0*b 2*c 1*d 3
  + a 0*b 2*c 3*d 1
  + a 0*b 3*c 1*d 2
  - a 0*b 3*c 2*d 1
  - a 1*b 0*c 2*d 3
  + a 1*b 0*c 3*d 2
  + a 1*b 2*c 0*d 3
  - a 1*b 2*c 3*d 0
  - a 1*b 3*c 0*d 2
  + a 1*b 3*c 2*d 0
  + a 2*b 0*c 1*d 3
  - a 2*b 0*c 3*d 1
  - a 2*b 1*c 0*d 3
  + a 2*b 1*c 3*d 0
  + a 2*b 3*c 0*d 1
  - a 2*b 3*c 1*d 0
  - a 3*b 0*c 1*d 2
  + a 3*b 0*c 2*d 1
  + a 3*b 1*c 0*d 2
  - a 3*b 1*c 2*d 0
  - a 3*b 2*c 0*d 1
  + a 3*b 2*c 1*d 0

def weight (a b c d : Quad R) : R :=
  2*a 1*b 0*c 3*d 2
  - a 1*b 2*c 3*d 0
  - a 1*b 3*c 0*d 2
  - a 2*b 0*c 3*d 1
  + 2*a 2*b 3*c 0*d 1
  - a 2*b 3*c 1*d 0
  - a 3*b 0*c 1*d 2
  - a 3*b 2*c 0*d 1
  + 2*a 3*b 2*c 1*d 0

def endDet (a b c d x y z w : Quad R) : R :=
  (a 2*x 3-a 3*x 2)*(b 3*y 2-b 2*y 3)*(c 0*z 1-c 1*z 0)*(d 1*w 0-d 0*w 1)
  - (a 2*x 3-a 3*x 2)*(b 0*y 3-b 3*y 0)*(c 0*z 1-c 1*z 0)*(d 2*w 1-d 1*w 2)
  - (a 2*x 3-a 3*x 2)*(b 2*y 0-b 0*y 2)*(c 1*z 3-c 3*z 1)*(d 1*w 0-d 0*w 1)
  - (a 3*x 1-a 1*x 3)*(b 3*y 2-b 2*y 3)*(c 0*z 1-c 1*z 0)*(d 0*w 2-d 2*w 0)
  + (a 3*x 1-a 1*x 3)*(b 2*y 0-b 0*y 2)*(c 1*z 3-c 3*z 1)*(d 0*w 2-d 2*w 0)
  - (a 3*x 1-a 1*x 3)*(b 2*y 0-b 0*y 2)*(c 3*z 0-c 0*z 3)*(d 2*w 1-d 1*w 2)
  - (a 1*x 2-a 2*x 1)*(b 3*y 2-b 2*y 3)*(c 3*z 0-c 0*z 3)*(d 1*w 0-d 0*w 1)
  - (a 1*x 2-a 2*x 1)*(b 0*y 3-b 3*y 0)*(c 1*z 3-c 3*z 1)*(d 0*w 2-d 2*w 0)
  + (a 1*x 2-a 2*x 1)*(b 0*y 3-b 3*y 0)*(c 3*z 0-c 0*z 3)*(d 2*w 1-d 1*w 2)

def evenSum (a b c d x y z w : Quad R) : R :=
  endDet a b c d x y z w
  + endDet a b c d x z w y
  + endDet a b c d x w y z
  + endDet a b c d y x w z
  + endDet a b c d y z x w
  + endDet a b c d y w z x
  + endDet a b c d z x y w
  + endDet a b c d z y w x
  + endDet a b c d z w x y
  + endDet a b c d w x z y
  + endDet a b c d w y x z
  + endDet a b c d w z y x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
theorem evenIdentity (a b c d x y z w : Quad R) :
    evenSum a b c d x y z w = weight a b c d * volume x y z w := by
  unfold evenSum endDet weight volume
  ring

end GraphMatroidApex
