import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000

namespace PhasePrefix
open Std Lean.Grind

theorem separation (i h : Nat) (pos : 1 ≤ i) (len : i ≤ 2*h) :
    let r := (i-1)/2
    r < i-r ∧ r < h ∧ i-h-1 ≤ r ∧ i-(i/2+1) = r := by
  dsimp
  omega

theorem difference {R : Type} [CommRing R] (x y s t a c h : R) :
    (x^2-a^2)*(y^2-c^2)-2*h*x*y-((s^2-a^2)*(t^2-c^2)-2*h*s*t) =
    (x-s)*((x+s)*(y^2-c^2)-2*h*y)+(y-t)*((y+t)*(s^2-a^2)-2*h*s) := by grind

theorem leading {R : Type} [CommRing R] (u v : R)
    (hd : u≠0 ∨ v≠0) (h : u+v=0) : u≠0 ∧ v≠0 ∧ v= -u := by grind

theorem triangular {R : Type} [CommRing R] (r r' u u' a c d : R)
    (g : c*d=1)
    (p : a*u+r=a*u'+r') (q : c*u=c*u') : r=r' ∧ u=u' := by
  have h' := congrArg (fun z => z*d) q
  grind

theorem slice {R : Type} [CommRing R] (x y s t a c h : R) :
    (x^2-a^2)*(y^2-c^2)-2*h*x*y-((s^2-a^2)*(t^2-c^2)-2*h*s*t) =
    a^2*(t^2-y^2)+x^2*(y^2-c^2)-s^2*(t^2-c^2)-2*h*(x*y-s*t) := by grind

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [LE R] in
theorem cost (J W a w r : R) :
    (4*W-2*a+2*(W-a)-(W-a))+(W-a)+2*(w-r)+2*r-4*(J-a)
      = 2*w+6*W-4*J := by grind

theorem zero (J W a w r d : R) (dep : 2*r ≤ w+d ∧ d ≤ w) :
    2*(4*W-2*a-2*(J-a)+r+w-2*d)-3*(w-d) ≤ 8*W-4*J := by grind

theorem active (J W a w r d s u v : R) (dep : 2*r ≤ w+d ∧ d ≤ w)
    (inactive : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ a) (count : s ≤ W-a-u-v) :
    2*(4*W-2*a+s-2*(J-a)+r+w-2*w+v)-(d-u) ≤ 10*W-4*J-w := by grind

theorem early (i w m J r : R) (high : m=i-1 ∧ 2*J=2-i ∧ r ≤ w) :
    2*(i-6*J-m+r)+5*w+2*w-r ≤ 2*(3*i+4*w-5) := by grind

theorem mid (i w W J K y : R) (low : i ≤ 1 ∧ W=i+w-1 ∧ 2*J=i)
    (range : i+2*w<2 ∧ 7*i+11*w<12)
    (bound : K ≤ i+2*w-2 ∨ K ≤ i-6*J+4*W ∨ 2*K ≤ 2*i-12*J+10*W-w)
    (pair : 2*y ≤ 2*K-(2-i-2*w)) : y<0 := by grind

theorem late (i w W J K y : R) (low : i ≤ 1 ∧ W=i+w-1 ∧ 2*J=i)
    (range : 3*i+10*w<8)
    (bound : K ≤ i+2*w-2 ∨ K ≤ i-6*J+3*W+w)
    (pair : 2*y ≤ 2*K-(2-i-2*w)) : i+2*w<2 ∧ y<0 := by grind

theorem high (i w J m K y : R) (upper : 1 ≤ i ∧ m=i-1 ∧ 2*J=2-i)
    (range : 7*i+10*w<12)
    (bound : K ≤ i+2*w-2 ∨ K ≤ i-6*J-2*m+4*w ∨ K ≤ 3*i+4*w-5)
    (pair : 2*y ≤ 2*K-(2-i-2*w)) : i+2*w<2 ∧ y<0 := by grind

theorem coverage (i w : R) (nonneg : 0 ≤ i ∧ 0 ≤ w ∧ i ≤ 2) :
    (6*(w+i)<7 ∨ (i ≤ 1 ∧ i+2*w<2 ∧ 7*i+11*w<12) ∨
      (i ≤ 1 ∧ 3*i+10*w<8) ∨ (1 ≤ i ∧ 7*i+10*w<12) ∨ 3*i+8*w<6) ↔
    (3*i ≤ 1 ∧ 6*(w+i)<7 ∨
     1 ≤ 3*i ∧ 3*i ≤ 2 ∧ i+2*w<2 ∨
     2 ≤ 3*i ∧ 37*i ≤ 32 ∧ 7*i+11*w<12 ∨
     32 ≤ 37*i ∧ i ≤ 1 ∧ 3*i+10*w<8 ∨
     1 ≤ i ∧ 13*i ≤ 18 ∧ 7*i+10*w<12 ∨
     18 ≤ 13*i ∧ 3*i+8*w<6) := by grind (splits := 60)

theorem endpoint : (1:Rat)/2-4/9=1/18 ∧ 2*(1+2*(4/9:Rat)-2)-(1-2*(4/9:Rat))= -1/3 ∧
    12-7*(18/13:Rat)=10*(3/13) ∧ 7*(32/37:Rat)+11*(20/37)=12 := by decide +kernel

end PhasePrefix
