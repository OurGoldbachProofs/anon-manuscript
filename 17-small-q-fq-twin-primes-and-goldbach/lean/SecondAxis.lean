import MixedStrip

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 24000000

namespace SecondAxis
open Std Lean.Grind

/-- The two gradient differences with the common order removed. -/
theorem divided_gap {A : Type} [CommRing A]
    (x y z w c H u v q : A) (hx : x-z=q*u) (hy : y-w=q*v) :
    x*(y^2-c^2)-H*y-(z*(w^2-c^2)-H*w) =
      q*(u*(y^2-c^2)+v*(z*(y+w)-H)) := by
  rw [MixedStrip.gradient_gap, hx, hy]
  grind

/-- The off-diagonal contribution has a factor from each half difference. -/
theorem elimination {A : Type} [CommRing A] (a b c d i x y p q : A)
    (inv : a*i=1) (first : a*x+b*y=p) (second : c*x+d*y=q) :
    (d-c*i*b)*y=q-c*i*p := by
  have f := congrArg (fun z => c*i*z) first
  have g := congrArg (fun z => z*c*x) inv
  grind

theorem distinguish (e j n t : Nat) (h : e ≤ t ∧ t < j) (bound : j+e<n) :
    j+e < 2*j ∧ j+e < n := by omega

theorem prefix_budget (W T a : Nat) (depth : T ≤ W) (ha : a ≤ W) :
    a+(T-a) ≤ W ∧ T ≤ a+(T-a) := by omega

theorem continuation (J a e v : Nat) (ha : a ≤ J) :
    2*J ≤ 2*a+v+e+(J-a)+(J-a-e-v) := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem singular (J W a t T : R) (bound : T ≤ a+t) :
    (5*W-2*a-a)-2*(J-a)-t ≤ 5*W-2*J-T := by grind

theorem regular (J W a e v T m : R)
    (cost : e ≤ T ∧ (v ≤ e ∨ v ≤ m))
    (balance : 5*T+W ≤ 2*J ∧ 3*T+W+2*m ≤ 2*J) :
    6*W-4*a-2*(2*(J-a)-e-v) ≤ 5*W-2*J-T := by grind

theorem gain (w W r J T g : R) (hr : r ≤ w)
    (bound : 2*g ≤ 2*J-W-w+T) :
    2*r+(2*w-r)+5*W-2*J-T ≤ 2*(w+2*W-g) := by grind

theorem lower (i w : R) (lo : 49*i ≥ 36 ∧ i ≤ 1)
    (len : 1 ≤ i+w ∧ 5*i+17*w < 12) :
    i+2*w < 2 ∧ 3*i+8*w-6 < w ∧ 3*i+8*w-6 < 4*(w+i-1) ∧
    3*i+8*w-6 < i-w ∧ 5*(3*i+8*w-6) < 5*(1-2*w)+1-w ∧
    3*(3*i+8*w-6) < 3*(1-2*w)+1-w := by grind

theorem upper (i w : R) (lo : 1 ≤ i ∧ 13*i ≤ 16)
    (len : 0 ≤ w ∧ 7*i+17*w < 14 ∧ 15*i+31*w < 28 ∧ 7*i+11*w < 12) :
    i+2*w < 2 ∧ 3*i+8*w-6 < w ∧ 3*i+8*w-6 < 4*w ∧
    3*i+8*w-6 < 2-i-w ∧ 5*(3*i+8*w-6) < 5*(2-i-2*w)+2-i-w ∧
    3*(3*i+8*w-6) < 3*(2-i-2*w)+4-3*i-w ∧
    3*i+8*w-6 < 6-4*i-3*w := by grind

theorem coverage (i w : R) :
    (19*(w+i)<22 ∨ 11*w+9*i<12 ∨ (i ≤ 1 ∧ 5*i+17*w<12) ∨
      (1 ≤ i ∧ 7*i+17*w<14 ∧ 15*i+31*w<28 ∧ 7*i+11*w<12) ∨ 8*w+3*i<6) ↔
    (19*i ≤ 7 ∧ 19*(w+i)<22 ∨
     7 ≤ 19*i ∧ 49*i ≤ 36 ∧ 11*w+9*i<12 ∨
     36 ≤ 49*i ∧ i ≤ 1 ∧ 5*i+17*w<12 ∨
     1 ≤ i ∧ 19*i ≤ 21 ∧ 7*i+17*w<14 ∨
     21 ≤ 19*i ∧ 13*i ≤ 16 ∧ 15*i+31*w<28 ∨
     16 ≤ 13*i ∧ 23*i ≤ 30 ∧ 7*i+11*w<12 ∨
     30 ≤ 23*i ∧ 8*w+3*i<6) := by grind (splits := 60)

theorem endpoint : (2:Rat)/5 < 7/17 ∧ (7:Rat)/17-3/8=5/136 ∧
    1+3*(7/17:Rat)-2-5/34 = 3/34 ∧
    3+8*(7/17:Rat)-6=2*(5/34) ∧ 2-1-2*(7/17:Rat)=3/17 ∧
    1/2-(7/17:Rat)+(1-7/17)/10=5/34 := by decide +kernel

end SecondAxis
