import ZariskiCancellationCharZeroDimThree.ZczKInduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {R : Type} [CommRing R]

def capY (a b w : R) := b + a*w
def capZ (a b c w : R) := a*c-1+2*b*w+a*w^2
def capB (a b c w : R) := 2*w-3*a*c*w-b*c-3*b*w^2-a*w^3
def capL (u v b : R) := v*(v+1)+2*u*b

theorem surface (a b c w r : R) (h : a^2*c = b^2+a-r) :
    a*capZ a b c w = capY a b w ^ 2 - r := by
  unfold capZ capY
  rw [show r = b^2+a-a^2*c by rw [h]; ring]
  ring

theorem difference (a b c w r : R) (h : a^2*c = b^2+a-r) :
    a*capB a b c w = 2*r*w - capY a b w*(capZ a b c w+1) := by
  unfold capB capY capZ
  rw [show r = b^2+a-a^2*c by rw [h]; ring]
  ring

def dx (a b w r : R) := 4*r*capY a b w
def dw (a b c w : R) := capL (capY a b w) (capZ a b c w) (capB a b c w)
def dy (a b c w r : R) := 2*r*capZ a b c w - dx a b w r*w - a*dw a b c w
def dz (a b c w : R) := -2*capZ a b c w*capB a b c w+2*w*dw a b c w

theorem tangent_eq (a b c w r : R) (h : a^2*c = b^2+a-r) :
    2*a*dx a b w r*c + a^2*dz a b c w = 2*b*dy a b c w r + dx a b w r := by
  rw [show r = b^2+a-a^2*c by rw [h]; ring]
  unfold dy dz dx dw capL capY capZ capB
  ring

end

end ZariskiCancellationCharZeroDimThree.Cubic
