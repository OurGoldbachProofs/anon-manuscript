import ZariskiCancellationCharZeroDimThree.ZczCPeel
import ZariskiCancellationCharZeroDimThree.ZczCMotion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

def build (p c : R) (a : Row R) : Row R × R :=
  let s := a.1
  let u := a.2.1
  let m := a.2.2.1
  let e := a.2.2.2
  let x := s^2+c*u^3
  let l := p*axis p s x u m e
  ((s,u,ff s x m l,jj s x m l),pullW p s x u m e)

def read (p c : R) (a : Row R) (w : R) : Row R :=
  let s := a.1
  let u := a.2.1
  let f := a.2.2.1
  let j := a.2.2.2
  let x := s^2+c*u^3
  let m := aux s x f j
  (s,u,m,fifth p s x u m (lin s x f j) w)

theorem build_eq (p c : R) (a : Row R) :
    H p c (build p c a).1 + p^3*(build p c a).2 = 0 := by
  simp only [build, expandH, pull_eq]

theorem read_build (p c : R) (a : Row R) :
    read p c (build p c a).1 (build p c a).2 = a := by
  simp only [read, build, getM, getL, pull_fifth]

theorem build_read (p c : R) (a : Row R) (w : R) (h : H p c a + p^3*w = 0) :
    build p c (read p c a w) = (a,w) := by
  obtain ⟨s,u,f,j⟩ := a
  let x := s^2+c*u^3
  let m := aux s x f j
  let l := lin s x f j
  have hx : hh p s x u m l+p^3*w = 0 := by
    have he : H p c (s,u,ff s x m l,jj s x m l) = hh p s x u m l := expandH p c s u m l
    rw [← he]
    simpa only [m, l, x, getF, getJ] using h
  dsimp only [read, build]
  rw [push_l p s x u m l w hx, push_w p s x u m l w hx, getF, getJ]

end ZariskiCancellationCharZeroDimThree.Stable
