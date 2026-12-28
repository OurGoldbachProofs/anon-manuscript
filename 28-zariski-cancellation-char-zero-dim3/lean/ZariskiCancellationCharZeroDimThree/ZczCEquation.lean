import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

abbrev Row (A : Type) := A × A × A × A

def X (p c s u f : R) := s^2 + c*u^3 + p^2*f

def rel (p x u s f j : R) := x^2*f - (1+2*s*x)*j - p^2*j^2 - p*u

def H (p c : R) (a : Row R) :=
  rel p (X p c a.1 a.2.1 a.2.2.1) a.2.1 a.1 a.2.2.1 a.2.2.2

theorem determinant (p c s u f j : R) :
    let x := X p c s u f
    let y := s + x*(x-c*u^3)
    let z := s*x + p^2*j
    x*y - z*(z+1) = p^2*(H p c (s,u,f,j) + p*u) := by
  simp only [H, rel, X]
  ring

theorem solve_s (x s v : R) : s + x*(x-v) - x*(x-v) = s := by ring

theorem solve_f (p c s u f : R) : X p c s u f - s^2 - c*u^3 = p^2*f := by
  unfold X
  ring

theorem solve_j (p x s j : R) : s*x + p^2*j - s*x = p^2*j := by ring

end ZariskiCancellationCharZeroDimThree.Stable
