import ZariskiCancellationCharZeroDimThree.ZczCRoot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

def axis (p s x u m e : R) := u-p*qzero s x m+p^2*e

def pullW (p s x u m e : R) :=
  let a := axis p s x u m e;
  -e-p*(ff s x m (p*a))^3-qdiv s x m (p*a)*a

theorem pull_lift (p s x u m e : R) :
    liftH p s x u m (p*axis p s x u m e) (pullW p s x u m e) = axis p s x u m e := by
  unfold pullW liftH axis
  ring

theorem pull_eq (p s x u m e : R) :
    hh p s x u m (p*axis p s x u m e) + p^3*pullW p s x u m e = 0 := by
  rw [lift_cert, pull_lift, sub_self]

theorem pull_fifth (p s x u m e : R) :
    fifth p s x u m (p*axis p s x u m e) (pullW p s x u m e) = e := by
  rw [fifth, pull_lift]
  unfold pullW
  ring

theorem push_axis (p s x u m l w : R) (h : hh p s x u m l+p^3*w = 0) :
    axis p s x u m (fifth p s x u m l w) = liftH p s x u m l w := by
  symm
  apply sub_eq_zero.mp
  rw [axis, lift_fifth, h, mul_zero]

theorem push_l (p s x u m l w : R) (h : hh p s x u m l+p^3*w = 0) :
    p*axis p s x u m (fifth p s x u m l w) = l := by
  rw [push_axis p s x u m l w h]
  rw [lift_cert] at h
  exact (sub_eq_zero.mp h).symm

theorem push_w (p s x u m l w : R) (h : hh p s x u m l+p^3*w = 0) :
    pullW p s x u m (fifth p s x u m l w) = w := by
  simp only [pullW, push_l p s x u m l w h]
  rw [push_axis p s x u m l w h, fifth]
  ring

end ZariskiCancellationCharZeroDimThree.Stable
