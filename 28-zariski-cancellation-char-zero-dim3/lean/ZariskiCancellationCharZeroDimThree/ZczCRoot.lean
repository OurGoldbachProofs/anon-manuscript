import ZariskiCancellationCharZeroDimThree.ZczCExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

def root (p s x u m : R) := p*u-p^2*qzero s x m

def liftH (p s x u m l w : R) :=
  u-p*(qzero s x m+l*qdiv s x m l)-p^3*(ff s x m l)^3-p^2*w

def fifth (p s x u m l w : R) :=
  -w-p*(ff s x m l)^3-qdiv s x m l*liftH p s x u m l w

theorem root_cert (p s x u m : R) :
    let l := root p s x u m
    hh p s x u m l = p^3*((u-p*qzero s x m)*qdiv s x m l+p*(ff s x m l)^3) := by
  unfold hh root
  ring

theorem lift_cert (p s x u m l w : R) :
    hh p s x u m l + p^3*w = l - p*liftH p s x u m l w := by
  unfold hh liftH
  ring

theorem fifth_cert (p s x u m l w : R) :
    p^3*fifth p s x u m l w - (l-root p s x u m) =
      (p^2*qdiv s x m l-1)*(hh p s x u m l+p^3*w) := by
  unfold fifth root hh liftH
  ring

theorem lift_fifth (p s x u m l w : R) :
    liftH p s x u m l w - (u-p*qzero s x m+p^2*fifth p s x u m l w) =
      -p*qdiv s x m l*(hh p s x u m l+p^3*w) := by
  unfold fifth hh liftH
  ring

end ZariskiCancellationCharZeroDimThree.Stable
