import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace CenteredProjection
open Std Lean.Grind

theorem station (v j : Nat) (pos : 1 ≤ j ∧ j ≤ v) :
    v ≤ 2*(2*j+(v-j)/2) := by omega

theorem orderCap (x a b c : Nat) (ha : a ≤ x) :
    a+min x (2*b+c) ≤ min x (a+b)+min x b+min x (a+c) := by omega

theorem slot (h v t j p r : Nat)
    (balance : r+v+2*j=4*h) (span : t+j ≤ h+p) (hi : 100*v ≤ 301*h) :
    100*t ≤ 100*(r+j+p)+h := by omega

theorem positive {R : Type} [CommRing R] (m r a : R) :
    (r-m)+a=r+a-m := by grind

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem third (x v k L r : R) (span : 147*x ≤ 25 ∧ 100*v ≤ 1 ∧ 0 ≤ x)
    (cap : 2-7*x+r ≤ 3*k ∧ 0 ≤ r ∧ 1-5*x+r ≤ 2*k ∧ r ≤ L) :
    100*(10*x-1-3*k+v)< -1 ∧ 100*(15*x-1+2*r-6*k-L+4*v)< -1 := by grind

theorem exceptional (x y w b g d c : R)
    (domain : 0 ≤ d ∧ 0 ≤ g ∧ 0 ≤ b ∧ 0 ≤ y ∧ y ≤ x ∧ 6*y ≥ x ∧ 5*x ≤ w)
    (parts : w=b+d+g ∧ b ≤ x)
    (cap : (y ≤ b ∧ 4*y ≤ c) ∨ (b ≤ y ∧ (4*b+d ≤ c ∨ 3*b+y ≤ c))) :
    2*y+w ≤ 2*c+2*g+d := by grind

theorem pair (x w v c : R) (domain : 0 ≤ v ∧ v ≤ w ∧ 2*x ≤ w)
    (cost : (c=x ∨ c=v) ∧ c ≤ x ∧ c ≤ v) : 2*x ≤ 2*c+w-v := by grind

theorem union (x L w u d c g t l : R)
    (good : 1+x-L-u-4*d ≤ w)
    (crt : 2*(x-L)+w ≤ 2*c)
    (mass : g ≤ 4*x-c+u+2*d-3*u-4*l)
    (sign : 0 ≤ u ∧ t=1-5*x-L) :
    2*g ≤ 2*L-t+8*d-8*l := by grind

theorem density (u l c v : R) (h : 0 ≤ u ∧ 0 ≤ l ∧ l ≤ v ∧ c ≤ v) :
    4*l+3*u ≤ 2*l+3*u+3*v ∧ 3*c+2*u ≤ 2*l+3*u+3*v := by grind

theorem trim (x L l t e n d g : R)
    (delete : g>0 ∧ 2*x-l-L+t-n-e+g ≤ d) :
    2*x-l-L+t-d<n+e := by grind

theorem vertex : let x := (25:Rat)/147
    let b := 2*x-1/3
    let n := 8/3+2*x
    let e := -8/3-2*b
    b=1/147 ∧ 2*x-n-e=2*b ∧
    2*(n+2*e+3-4*x-2*b-4*b)+1-5*x=0 ∧
    (17:Rat)/100<x ∧ 25-147*(17/100:Rat)=1/100 ∧
    (301:Rat)/400-3/4=1/400 := by decide +kernel

end CenteredProjection
