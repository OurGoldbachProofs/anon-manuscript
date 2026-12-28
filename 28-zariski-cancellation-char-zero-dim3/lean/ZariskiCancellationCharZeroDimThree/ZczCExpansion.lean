import ZariskiCancellationCharZeroDimThree.ZczCLinear

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

def q (s x f j : R) := 2*x*f^2 - 2*s*f*j - j^2

def qdiv (s x m l : R) :=
  let b := -(1-2*s*x)
  2*x*(4*s^2)*(ff s x m l + ff s x m 0) -
    2*s*(4*s^2*jj s x m l + ff s x m 0*b) - b*(jj s x m l + jj s x m 0)

def qzero (s x m : R) := q s x (ff s x m 0) (jj s x m 0)

theorem qconstant (s x m : R) :
    qzero s x m = m^2*(2*x+6*s*x^2+4*s^2*x^3-x^4) := by
  unfold qzero q ff jj
  ring

theorem qdiff (s x m l : R) :
    q s x (ff s x m l) (jj s x m l) = qzero s x m + l*qdiv s x m l := by
  unfold qdiv qzero q ff jj
  ring

theorem expansion (p s x u f j : R) :
    rel p (x+p^2*f) u s f j = lin s x f j - p*u + p^2*q s x f j + p^4*f^3 := by
  unfold rel lin q
  ring

def hh (p s x u m l : R) := l-p*u+p^2*(qzero s x m+l*qdiv s x m l)+p^4*(ff s x m l)^3

theorem expandH (p c s u m l : R) :
    let x := s^2+c*u^3
    H p c (s,u,ff s x m l,jj s x m l) = hh p s x u m l := by
  simp only [H, X, expansion, getL, qdiff, hh]

end ZariskiCancellationCharZeroDimThree.Stable
