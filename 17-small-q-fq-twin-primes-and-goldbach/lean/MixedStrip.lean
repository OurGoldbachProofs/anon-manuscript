import MixedIncidence
import FiberGain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

namespace MixedStrip
open Std Lean.Grind

theorem local_degree {A : Type} [CommRing A]
    (x y a c r H : A) :
    (x^2-a^2)*(y^2-c^2)-2*H*x*y+r*x =
    (y^2-c^2)*x^2 + (r-2*H*y)*x - a^2*(y^2-c^2) := by grind

theorem gradient_gap {A : Type} [CommRing A] (x y z w c H : A) :
    x*(y^2-c^2)-H*y-(z*(w^2-c^2)-H*w) =
    (x-z)*(y^2-c^2)+(y-w)*(z*(y+w)-H) := by grind

theorem opposite_coefficient {A : Type} [CommRing A] (y v : A) :
    (y+v)^2-y^2=v*(2*y+v) := by grind

theorem digit_count (h i d : Nat) (short : i+2*d ≤ 2*h) (band : h ≤ i+d) :
    let J := h - i/2 - (h-i)
    let W := d-(h-i)
    W ≤ J ∧ 2*J ≤ min i (2*h-i)+1 ∧ min i (2*h-i) ≤ 2*J ∧
    W+h=i+d-(i-h) := by dsimp; omega

theorem delay (J W a : Nat) (range : a ≤ W ∧ W ≤ J) :
    3*W+2*(W-a)+2*J=5*W+2*(J-a) := by omega

theorem overlap (j k b o rd re l p : Nat)
    (depth : rd ≤ 2*j ∧ re ≤ 2*k)
    (combine : j+k=b+o) (cost : rd+re ≤ 2*l+2*p+2*o) :
    2*b ≤ 2*l+2*p+(2*j-rd)+(2*k-re) := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem lengths (i w J W m : R) (band : 1 ≤ i+w ∧ i+2*w ≤ 2 ∧ 0 ≤ w)
    (dep : (i ≤ 1 ∧ 2*J=i ∧ m=0 ∧ W=i+w-1) ∨
      (1 ≤ i ∧ 2*J=2-i ∧ m=i-1 ∧ W=w)) :
    0 ≤ W ∧ W ≤ J ∧ 4*J+2*m=2*W-2*w+2 ∧ i+2*W-4*J-2*m=i+2*w-2 := by
  grind

theorem diagonal (w W r d z g : R)
    (simple : 2*r ≤ w+d ∧ r ≤ w ∧ 0 ≤ z ∧ z ≤ d)
    (gain : 2*g ≤ w ∧ g ≤ 2*W) :
    (z ≤ W → r+z-d-2*z ≤ w-g) ∧ (W ≤ z → r+z-d-2*W ≤ w-g) := by grind

theorem delayed (w W r J a g : R)
    (hr : r ≤ w) (gain : 2*g ≤ 2*J-W-w) :
    2*r+(2*w-r)+(5*W-2*a)-2*(J-a) ≤ 2*(w+2*W-g) := by grind

theorem early (w r J m g : R) (hr : r ≤ w) (gain : 2*g ≤ 4*J-2*m-3*w) :
    2*r+(2*w-r)+6*w-2*(2*J-m) ≤ 2*(3*w-g) := by grind

theorem retained (j k b o l p u v t A B : R)
    (lift : 2*A ≤ -4*j-t-u ∧ 2*B ≤ -4*k-t-v)
    (coef : j+k=b+o ∧ 2*(b-l-p) ≤ u+v) :
    2*(A+B) ≤ -4*(b+o)-2*t-2*(b-l-p) := by grind

theorem coupon (i w b l z P p o r g K y : R)
    (band : 1 ≤ i+w ∧ i+2*w ≤ 2 ∧ 0 ≤ w ∧ 0 ≤ i)
    (dep : 0 ≤ z ∧ z ≤ 2*b ∧ z ≤ 2*P ∧ 0 ≤ p ∧ 0 ≤ o ∧
       0 ≤ l ∧ l ≤ b ∧ 0 ≤ r ∧ 2*(b-l-p) ≤ r)
    (geo : K ≤ i+3*w-2-g)
    (raw : y ≤ K+z-2*b-l-P-2*p)
    (paths : y ≤ K-P-1+z-2*b-2*p ∨ 2-i-2*w ≤ 2*(b+l) ∨
        y ≤ K-P+l-(2-i-2*w)-2*p-2*o ∨
        4*y ≤ 4*K-4*P-2*(2-i-2*w)-8*p-8*o-r) :
    2*y ≤ 3*i+8*w-6-2*g := by grind

theorem middle (i w x L t z K y : R)
    (depth : i+z+2*t ≤ L ∧ 0 ≤ i ∧ 0 ≤ z) (low : 1 ≤ 7*x ∧ 7 ≤ 19*i)
    (len : x=i+w-1)
    (geo : 2*K ≤ 4*x-L+2*t-2*x+z ∨ 2*K ≤ 4*x-2*L+2*t+z ∨
      2*K ≤ 9*x-1-L+2*t+z)
    (pair : 2*y ≤ 2*K-(2-i-2*w)) (ht : 0 ≤ t) :
    2*y ≤ 11*x-1-2*i := by grind

theorem lower_strip (i w : R) (lo : 57*i ≥ 43 ∧ i ≤ 1)
    (len : 1 ≤ i+w ∧ 3*i+10*w < 7) :
    i+2*w < 2 ∧ 3*i+8*w-6 < w ∧ 3*i+8*w-6 < 4*(w+i-1) ∧
    3*i+8*w-6 < 1-2*w := by grind

theorem upper_strip (i w : R) (lo : 1 ≤ i ∧ 23*i ≤ 30)
    (len : 0 ≤ w ∧ 4*i+10*w < 8 ∧ 7*i+11*w < 12) :
    i+2*w < 2 ∧ 3*i+8*w-6 < w ∧ 3*i+8*w-6 < 4*w ∧
    3*i+8*w-6 < 2-i-2*w ∧ 3*i+8*w-6 < 6-4*i-3*w := by grind

theorem central_strip (i w : R) (range : 7 ≤ 19*i ∧ 57*i ≤ 43)
    (len : 11*w+9*i < 12) : i+2*w < 2 ∧ 4*(w+i-1)<1 := by grind

theorem coverage (i w : R) :
    (19*(w+i)<22 ∨ 11*w+9*i<12 ∨
      (i ≤ 1 ∧ 10*w+3*i<7) ∨
      (1 ≤ i ∧ 10*w+4*i<8 ∧ 11*w+7*i<12) ∨ 8*w+3*i<6) ↔
    (19*i ≤ 7 ∧ 19*(w+i)<22 ∨
     7 ≤ 19*i ∧ 57*i ≤ 43 ∧ 11*w+9*i<12 ∨
     43 ≤ 57*i ∧ i ≤ 1 ∧ 10*w+3*i<7 ∨
     1 ≤ i ∧ 13*i ≤ 16 ∧ 10*w+4*i<8 ∨
     16 ≤ 13*i ∧ 23*i ≤ 30 ∧ 11*w+7*i<12 ∨
     30 ≤ 23*i ∧ 8*w+3*i<6) := by grind

theorem crossing : (1:Rat)+2*(2/5)<2 ∧ 3+8*(2/5:Rat)>6 ∧
    3+8*(2/5:Rat)-6=1-2*(2/5:Rat) ∧
    3+8*(3/8:Rat)-6-(1-2*(3/8:Rat))= -1/4 := by decide +kernel

end MixedStrip
