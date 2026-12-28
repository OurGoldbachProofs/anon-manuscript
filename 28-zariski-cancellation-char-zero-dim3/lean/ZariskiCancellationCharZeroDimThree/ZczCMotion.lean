import ZariskiCancellationCharZeroDimThree.ZczCEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

def dd (c u v w : R) := c*w*(u^2 + u*v + v^2)

def move (p c w : R) (a : Row R) : Row R :=
  let s := a.1
  let u := a.2.1
  let x := X p c s u a.2.2.1
  let v := u - p^2*w
  let d := dd c u v w
  (s-p^2*x*d, v, a.2.2.1+(1+2*s*x)*d-p^2*x^2*d^2, a.2.2.2+x^2*d)

theorem dd_spec (p c u w : R) :
    c*(u-p^2*w)^3 = c*u^3 - p^2*dd c u (u-p^2*w) w := by
  unfold dd
  ring

theorem motion_x (p c w s u f x : R) :
    let d := dd c u (u-p^2*w) w
    X p c (s-p^2*x*d) (u-p^2*w) (f+(1+2*s*x)*d-p^2*x^2*d^2) = X p c s u f := by
  unfold X
  rw [dd_spec]
  ring

theorem motion_rel (p x s u f j w d : R) :
    rel p x (u-p^2*w) (s-p^2*x*d) (f+(1+2*s*x)*d-p^2*x^2*d^2) (j+x^2*d) =
      rel p x u s f j + p^3*w := by
  unfold rel
  ring

theorem motion_H (p c w : R) (a : Row R) : H p c (move p c w a) = H p c a + p^3*w := by
  simp only [H, move, motion_x]
  exact motion_rel _ _ _ _ _ _ _ _

theorem motion_neg (p c w : R) (a : Row R) : move p c (-w) (move p c w a) = a := by
  obtain ⟨s,u,f,j⟩ := a
  have hv : u-p^2*w-p^2*(-w) = u := by ring
  have hd : dd c (u-p^2*w) u (-w) = -dd c u (u-p^2*w) w := by unfold dd; ring
  simp only [move, motion_x, hv, hd, Prod.mk.injEq]
  refine ⟨?_, True.intro, ?_, ?_⟩ <;> ring

end ZariskiCancellationCharZeroDimThree.Stable
