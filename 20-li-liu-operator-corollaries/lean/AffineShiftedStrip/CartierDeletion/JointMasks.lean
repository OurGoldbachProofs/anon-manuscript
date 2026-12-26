import AffineShiftedStrip.CartierDeletion.TraceBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

namespace AffineShiftedStrip.CartierDeletion
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- Fix the nonzero half difference c at a mask prime. -/
theorem parametrization (cancel : ∀ z : R, 2*z=0 → z=0) (H x a y c : R)
    (h : (x+a)*(y+c)=H) (k : (x-a)*(y-c)=H) :
    x*(y^2-c^2)=H*y ∧ a*(y^2-c^2)= -(H*c) := by
  have u := congrArg (fun v => v*(y-c)) h
  have v := congrArg (fun w => w*(y+c)) k
  have ux := cancel (x*(y^2-c^2)-H*y) (by grind)
  have ua := cancel (a*(y^2-c^2)+H*c) (by grind)
  grind

theorem second_sheet (domain : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (y v a : R) (ha : a ≠ 0) (eq : a*y^2=a*v^2) :
    y=v ∨ y= -v := by
  have t := domain a ((y-v)*(y+v)) (by grind)
  have k := domain (y-v) (y+v)
  grind

theorem opposite_poles (r s : R) (two : (2:R) ≠ 0) (hs : s ≠ 0)
    (dom : ∀ x y : R, x*y=0 → x=0 ∨ y=0) : r+s ≠ 0 ∨ r-s ≠ 0 := by
  have z := dom 2 s
  grind

/-- Empty choices are discarded before the count for a nonzero
    joint annihilator. u is the total dropped depth at record primes. -/
theorem joint_kernel (h s B u : Nat) (hh : h ≤ s) (hu : h+u < s+B) :
    (s+B-u)-h+u=s-h+B := by
  omega

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem zero_extension (x B L t V G e : R)
    (ht : 2*t ≤ L) (hv : V ≤ L) (hg : G ≤ -1-B)
    (h : 2*e ≤ 2*(2*(1+x)-L+t-1+G)+V) :
    e ≤ 2*x-B := by
  grind

/-- The paired mask coefficient costs half its degree on nonzero
    mask frequencies. u accounts for both inactive and repeated depth. -/
theorem active_extension (x B L t u a b w saved e : R)
    (ht : 2*t ≤ L) (ha : 2*a ≤ 2*(x-u)+B)
    (hb : b ≤ 4*x-saved)
    (hw : w ≤ 2*saved)
    (h : 2*e ≤ 2*(-L+t+a+b+u)-(1+x-L)+w) :
    2*e ≤ 9*x-1+B := by
  grind

theorem exceptional_twists (x w cost : R) (hx : 1 ≤ 7*x)
    (hw : 0 ≤ w) (h : cost ≤ 0 ∨ (x ≤ w ∧ cost ≤ x-4*x) ∨
      (w ≤ x ∧ 2*cost ≤ w-8*w)) : cost ≤ 0 := by
  grind

def Joint (x b p l g S u : R) : Prop :=
  2*u ≤ 2*(b-p)+S+2*x-l-(b-g-l-p) ∨
  4*u ≤ 2*(2*(b-p)+S-l)+9*x-1+(b-g-l-p)

theorem assemble_joint (x b p l g S u e f : R)
    (hx : 1 ≤ 7*x) (hg : g+l+p ≤ b)
    (m : e ≤ 2*x-(b-g-l-p) ∨ 2*e ≤ 9*x-1+(b-g-l-p))
    (diff : f ≤ e-l ∨ f ≤ -l)
    (pair : 2*u ≤ 2*(b-p)+S+f) : Joint x b p l g S u := by
  unfold Joint
  grind

theorem joint_fourth (x b B D l e K : R)
    (mass : D ≤ 2*x-l-B ∨ 2*D ≤ 9*x-1-l*2+B)
    (point : e ≤ -3+3*x+b)
    (pair : K ≤ D+e) :
    K ≤ -3+5*x+b-l-B ∨ 2*K ≤ -7+15*x+2*b-2*l+B := by
  grind

end AffineShiftedStrip.CartierDeletion
