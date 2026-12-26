import SecondAxis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000

namespace CollisionWindow
open Std Lean.Grind

/-- A divided difference uses one more factor of the uniformizer
    when the variable enters through its square. -/
theorem both_squares {R : Type} [CommRing R] (c d e f u t : R)
    (h : d-c=u*t) (hc : d+c=e*f) : d^2-c^2=u*e*(f*t) := by grind

theorem divided {R : Type} [CommRing R] (c d x y u t b : R)
    (h : d-c=u*t) (k : y-x=u*b) : d*y-c*x=u*(t*y+c*b) := by grind

theorem one_reading {R : Type} [CommRing R] (noZero : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (m a b z : R) (hm : m ≠ 0) (p : m*a+z=0) (q : m*b+z=0) :
    a=b := by
  have h := noZero m (a-b) (by grind)
  grind

theorem same_prefix (J W p a u : Nat) (ran : a ≤ W ∧ W ≤ J)
    (digit : p ≤ u) :
    min W (J-p) ≤ a+(u-p)+min (W-a) (J-a-u) := by omega

theorem equal_prefix (J W p a : Nat) (ran : a ≤ W ∧ W ≤ J) :
    min W (J-p) ≤ a+(J-a-p) := by omega

theorem weighted_pairs (J W p a u : Nat) (ran : a ≤ W ∧ W ≤ J)
    (digit : p ≤ u) :
    4*W-2*a+(W-a)+2*J+min W (J-p) ≤
      5*W+2*(J-a)+(u-p)+min (W-a) (J-a-u) := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem diagonal (w r d a : R)
    (len : 2*r ≤ w+d ∧ 0 ≤ d ∧ d ≤ w)
    (cost : 2*a ≤ -4*d-3*(w-d)) : r+w+a ≤ 0 := by grind

theorem five (W J a w r d s u v : R)
    (dep : 2*r ≤ w+d ∧ d ≤ w)
    (inactive : 0 ≤ u ∧ 0 ≤ v)
    (count : s ≤ W-u-v) :
    2*(4*W-2*a+s-(J-a)+r+w-2*w+v) - (d-u) ≤
      10*W-2*J-w+2*(-a) := by grind

theorem inactive (W J a w r d : R) (dep : 2*r ≤ w+d ∧ d ≤ w) (ha : 0 ≤ a) :
    2*(4*W-2*a-(J-a)+r+w-2*d)-3*(w-d) ≤ 8*W-2*J := by grind

theorem six (J W w r m gain : R) (hr : r ≤ w)
    (g : 2*gain ≤ 2*J-W-w+m) :
    2*r+2*w-r+5*W-2*J-m ≤ 2*(w+2*W-gain) := by grind

theorem middle (i w x K y : R) (low : 0 ≤ i ∧ i ≤ 1 ∧ 0 ≤ w ∧ x=w+i-1)
    (range : 3*i+5*w < 5 ∧ 8*i+11*w < 12)
    (bound : K ≤ i+2*w-2 ∨ 2*K ≤ 8*x-3*i ∨ 2*K ≤ 10*x-3*i-w)
    (pair : 2*y ≤ 2*K-(2-i-2*w)) : i+2*w<2 ∧ y<0 := by grind

theorem lower (i w : R)
    (band : 0 ≤ i ∧ i ≤ 1 ∧ 1 ≤ i+w ∧ 2*i+9*w < 6) :
    i+2*w < 2 ∧ 3*i+8*w-6 < 2*w ∧ 3*i+8*w-6 < i-w := by grind

theorem upper (i w : R)
    (band : 1 ≤ i ∧ 0 ≤ w ∧ 4*i+9*w < 8 ∧ 7*i+11*w < 12) :
    i+2*w < 2 ∧ 3*i+8*w-6 < 2*w ∧ 3*i+8*w-6 < 2-i-w ∧
    2*(3*i+8*w-6) < 8-5*i-4*w ∧ 3*i+8*w-6 < 6-4*i-3*w := by grind

theorem coverage (i w : R) (nonneg : 0 ≤ i ∧ 0 ≤ w ∧ i ≤ 2) :
    (6*(w+i)<7 ∨ (i ≤ 1 ∧ 3*i+5*w<5 ∧ 8*i+11*w<12) ∨
      (i ≤ 1 ∧ 2*i+9*w<6) ∨
      (1 ≤ i ∧ 4*i+9*w<8 ∧ 7*i+11*w<12) ∨ 3*i+8*w<6) ↔
    (12*i ≤ 5 ∧ 6*(w+i)<7 ∨
     5 ≤ 12*i ∧ 7*i ≤ 5 ∧ 3*i+5*w<5 ∨
     5 ≤ 7*i ∧ 25*i ≤ 21 ∧ 8*i+11*w<12 ∨
     21 ≤ 25*i ∧ i ≤ 1 ∧ 2*i+9*w<6 ∨
     1 ≤ i ∧ 19*i ≤ 20 ∧ 4*i+9*w<8 ∨
     20 ≤ 19*i ∧ 23*i ≤ 30 ∧ 7*i+11*w<12 ∨
     30 ≤ 23*i ∧ 3*i+8*w<6) := by grind (splits := 80)

theorem endpoint : (4:Rat)/9-7/17=5/153 ∧ 1/2-(4:Rat)/9=1/18 ∧
    3+8*(4/9:Rat)-6=1-4/9 ∧ 1+3*(4/9:Rat)-2-5/18=1/18 := by decide +kernel

end CollisionWindow
