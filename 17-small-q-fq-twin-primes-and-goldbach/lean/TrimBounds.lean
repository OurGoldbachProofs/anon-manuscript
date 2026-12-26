import Std
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

namespace TrimBounds
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem direction (x v c : R) (h : 41*x+10000*c ≤ 7 ∧ 25*v ≤ 1)
    (hc : 0 < c ∧ 1000000*c ≤ 1 ∧ 29*x+4*v+10000*c ≤ 5) :
    17*x-3+v < -6*c ∧ 29*x-5+4*v < -12*c ∧ 50*(9*x-1+4*c) < 27 := by grind

theorem trim (x l b n e g t D c : Rat)
    (h : D=2*x-l-b+t-n-e) :
    2*x-l-b+t-2*g-(c+max 0 (D-2*g)) ≤ n+e-c := by grind

theorem savings (x b v d u : Rat)
    (h : 2*x ≥ 2*d+v ∧ 0 ≤ b ∧ 0 ≤ v ∧ u ≥ d) :
    v+2*d ≤ 2*(x+b) ∧ v+2*d+2*max 0 (x+b-u) ≤ 2*(x+b)+v := by grind

theorem retained (x b d U j s a : R)
    (h : s=1+x ∧ a ≥ d ∧ a+j < x+b) :
    -s-2*b+(U+j)+(x+b-a-j) ≤ -1-b-d+U := by grind

theorem split (x y m w g d c : Rat)
    (h : 0 ≤ m ∧ m ≤ x ∧ 0 ≤ d ∧ 0 ≤ g ∧ w=m+g+d ∧ 5*x ≤ w)
    (hy : x ≤ 6*y ∧ y ≤ x)
    (hc : (m ≥ y ∧ c ≥ 4*y) ∨ (m < y ∧ c ≥ 3*m+min y (m+d))) :
    2*c+2*g+d ≥ 2*y+w := by grind

theorem corr (x v w : Rat) (h : 0 ≤ v ∧ v ≤ w ∧ 5*x ≤ w) :
    2*min x v+w-v ≥ 2*x := by grind

theorem deep (a b c d m v : R)
    (h : a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m ∧ m ≤ v) :
    4*v+a+b+c+d-2*m ≤ 6*v := by grind

theorem exception (n : Nat) (h : 1 ≤ n ∧ n ≤ 4) :
    1+(n-2) ≤ n ∧ n-2 ≤ 2 := by omega

theorem endpoints :
    (25:Rat)/147 < 1707/10000 ∧ (1707:Rat)/10000 < 7/41 ∧
    2+2*(7/41:Rat)=96/41 ∧ 2+2*(1707/10000:Rat)=11707/5000 ∧
    7-41*(1707/10000:Rat)=10000*(13/100000000) ∧
    5-29*(1707/10000:Rat)-4*(3/250)>10000*(13/100000000) ∧
    (3+(3/250:Rat))/4=753/1000 ∧ (3+(17/1000:Rat))/4=3017/4000 ∧
    (3+(1/25:Rat))/4=19/25 := by decide +kernel

end TrimBounds
