import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

namespace PrefixGain
open Std Lean.Grind

theorem difference {R : Type} [CommRing R] (z t u v a c h b : R) :
    (((z+b*u)^2-a^2)*((t+b*v)^2-c^2)-2*h*(z+b*u)*(t+b*v))-
    ((z^2-a^2)*(t^2-c^2)-2*h*z*t) =
    b*(u*((2*z+b*u)*((t+b*v)^2-c^2)-2*h*(t+b*v))+
      v*((2*t+b*v)*(z^2-a^2)-2*h*z)) := by grind

theorem normalized {R : Type} [CommRing R] (z t u v c h b : R) :
    (z+b*u)*((t+b*v)^2-c^2)-h*(t+b*v)-(z*(t^2-c^2)-h*t) =
    b*(u*((t+b*v)^2-c^2)+v*(z*(2*t+b*v)-h)) := by grind

theorem central {R : Type} [CommRing R] (x y h : R) :
    (x*y^2-h*y)*(y*x^2-h*x) = x*y*(x*y-h)^2 := by grind

theorem simple {R : Type} [CommRing R] (r s h : R) :
    r*(r-h)^2-s*(s-h)^2 =
      (r-s)*(r^2+r*s+s^2-2*h*(r+s)+h^2) := by grind

theorem phaseZero {R : Type} [CommRing R] (a b : R)
    (aa : a*a=0) (bb : b*b=0) (ab : a*b=0) :
    (-1-b)+(-1-a)*(-1+a-b)=0 ∧
    (1-b)*(-1-2*b)= -1-b ∧ (1-a)*(-1-2*a)= -1-a := by grind

theorem velocity {R : Type} [CommRing R] (a b : R)
    (aa : a*a=0) (bb : b*b=0) (ab : a*b=0) :
    let v := -1+a-b
    let d := -2+2*a
    let f := -4+2*a+2*b
    let e := -2+2*b
    (-2)*((-1-2*b)*(d+f*v)+(-1-2*a)*(f+e*v)) = -16*(a-b) := by
  dsimp
  grind

theorem residue {R : Type} [CommRing R] (a b : R) (p : (3:R)=0) :
    -16*(a-b)= b-a := by grind

theorem twoLines {R : Type} [CommRing R] (a b c d : R) :
    a^2*c^2-b^2*d^2 = (a*c-b*d)*(a*c+b*d) := by grind

theorem tailCount (n j t x y : Nat)
    (bounds : j ≤ t ∧ t ≤ n) (hit : t-j ≤ x+y) :
    t ≤ j+min (n-j) x+min (n-j) y := by omega

theorem readout (p t r n : Nat) (ht : t < p) (hn : p < n) (last : n+t ≤ r) :
    n+t < 2*n ∧ n ≤ r ∧ r-p ≤ t+(r-p-t) := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem costs (i J w m t K : R)
    (hi : 2*J=2-i ∧ m=i-1)
    (b : 2*K ≤ 2*(i-6*J-m-t)+9*w-2*(J-t)) :
    2*K-(2-i-2*w) ≤ 8*i+11*w-14 := by grind

theorem exceptional (i J w m K : R)
    (hi : 2*J=2-i ∧ m=i-1)
    (b : K ≤ i-6*J-2*m+4*w) :
    2*K-(2-i-2*w) ≤ 5*(i+2*w-2) := by grind

theorem envelope (i w : R) (dom : 0 ≤ i ∧ 0 ≤ w ∧ i ≤ 2) :
    (10000*(w+i)<11707 ∨ i+2*w<2 ∧ (i ≤ 1 ∨ 8*i+11*w<14) ∨ 3*i+8*w<6) ↔
    (5000*i ≤ 1707 ∧ 10000*(w+i)<11707 ∨
      1707 ≤ 5000*i ∧ 5*i ≤ 6 ∧ i+2*w<2 ∨
      6 ≤ 5*i ∧ 31*i ≤ 46 ∧ 8*i+11*w<14 ∨
      46 ≤ 31*i ∧ 3*i+8*w<6) := by grind (splits := 60)

theorem cuts :
    8*(6/5:Rat)+11*(2/5)=14 ∧
    8*(46/31:Rat)+11*(6/31)=14 ∧ 3*(46/31:Rat)+8*(6/31)=6 ∧
    2/5-(12-7*(6/5:Rat))/10=1/25 ∧ (14-8*(18/13:Rat))/11-3/13=5/143 := by
  decide +kernel

end PrefixGain
