import ZariskiCancellationCharZeroDimThree.ZczCEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

def lin (s x f j : R) := x^2*f-(1+2*s*x)*j
def aux (s x f j : R) := (1-2*s*x)*f+4*s^2*j
def ff (s x m l : R) := 4*s^2*l+(1+2*s*x)*m
def jj (s x m l : R) := -(1-2*s*x)*l+x^2*m

theorem det_one (s x : R) : 4*s^2*x^2+(1+2*s*x)*(1-2*s*x) = 1 := by ring

@[simp] theorem getF (s x f j : R) : ff s x (aux s x f j) (lin s x f j) = f := by
  unfold ff aux lin
  ring

@[simp] theorem getJ (s x f j : R) : jj s x (aux s x f j) (lin s x f j) = j := by
  unfold jj aux lin
  ring

@[simp] theorem getL (s x m l : R) : lin s x (ff s x m l) (jj s x m l) = l := by
  unfold lin ff jj
  ring

@[simp] theorem getM (s x m l : R) : aux s x (ff s x m l) (jj s x m l) = m := by
  unfold aux ff jj
  ring

end ZariskiCancellationCharZeroDimThree.Stable
