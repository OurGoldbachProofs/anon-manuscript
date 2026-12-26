import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace GradientSlice
open Std Lean.Grind

theorem scale (j n : Nat) : 7*j+n = 2*(2*j)+(3*j+n) := by omega

theorem depth (v j k t u : Nat) (hd : 2 ≤ v ∧ min j k ≤ t ∧ t ≤ u) :
    j+k+t+2 ≤ v+max j k+2*u := by omega

theorem phase {R : Type} [CommRing R] (x y z t a c h : R) :
    (x^2-a^2)*(y^2-c^2)-2*h*x*y-((z^2-a^2)*(t^2-c^2)-2*h*z*t) =
    (y^2-c^2)*x^2-(t^2-c^2)*z^2+(t^2-y^2)*a^2-2*h*(x*y-z*t) := by grind

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem budget (W a u r b q : R)
    (ha : 0 ≤ a) (bound : b ≤ 2*W-a+(W-a-u))
    (rest : q ≤ 2*W-a) :
    2*(b+u-r+r+2*a)+q ≤ 8*W := by grind

theorem normalization (j s : Nat) :
    (3*j+s)+j = 4*j+s := by omega

theorem lowImage (p t : Nat) (dep : 2*t ≤ p) :
    6*(p-t)-t+(6*t-t) = 6*p-2*t := by omega

theorem early (i J w j s p a b K t u : R)
    (hi : 2*J=2-i ∧ p=i-1 ∧ w ≤ J)
    (pos : 0 ≤ j ∧ j ≤ p ∧ 0 ≤ s)
    (cut : t=s ∧ s ≤ p+w-j ∨ t=p+w-j ∧ p+w-j ≤ s)
    (loss : u=2*s ∧ 2*s ≤ p-j ∨ u=p-j ∧ p-j ≤ 2*s)
    (single : a ≤ -j-5*J ∧ a ≤ -6*J-j+s-u)
    (sum : b ≤ -j-t-5*(J-w) ∧ b ≤ a+6*w)
    (cost : 2*K ≤ i+a+b+3*w) :
    2*K ≤ 6*i-10+9*w-2*J ∨ 2*K ≤ 6*i-10+7*w-p := by grind

theorem common (i w W m J K y : R)
    (ranges : (i ≤ 1 ∧ W=i+w-1 ∧ 2*J=i ∧ m=0) ∨
              (1 ≤ i ∧ W=w ∧ 2*J=2-i ∧ m=i-1))
    (cap : K ≤ i+2*w-2 ∨ K ≤ i-6*J-2*m+4*W)
    (pair : 2*y ≤ 2*K-(2-i-2*w)) (bound : i+2*w<2) : y<0 := by grind

theorem upper (i w K y J : R) (hi : 2*J=2-i ∧ 1 ≤ i)
    (bound : i+2*w<2 ∧ 8*i+11*w<14)
    (cap : 2*K ≤ 6*i-10+9*w-2*J ∨ 2*K ≤ 6*i-10+7*w-(i-1))
    (pair : 2*y ≤ 2*K-(2-i-2*w)) : y<0 := by grind

theorem envelope (i w : R) (dom : 0 ≤ i ∧ 0 ≤ w ∧ i ≤ 2) :
    (100*(w+i)<117 ∨ i+2*w<2 ∧ (i ≤ 1 ∨ 8*i+11*w<14) ∨ 3*i+8*w<6) ↔
    (50*i ≤ 17 ∧ 100*(w+i)<117 ∨
      17 ≤ 50*i ∧ 5*i ≤ 6 ∧ i+2*w<2 ∨
      6 ≤ 5*i ∧ 31*i ≤ 46 ∧ 8*i+11*w<14 ∨
      46 ≤ 31*i ∧ 3*i+8*w<6) := by grind (splits := 60)

theorem knots : (1:Rat)-16/37-20/37=1/37 ∧
    (1:Rat)-3/5=2/5 ∧ 8*(46/31:Rat)+11*(6/31)=14 ∧
    3*(46/31:Rat)+8*(6/31)=6 ∧ (14-8*(18/13:Rat))/11-3/13=5/143 ∧
    (2:Rat)/5-(12-7*(6/5:Rat))/10=1/25 := by decide +kernel

end GradientSlice
