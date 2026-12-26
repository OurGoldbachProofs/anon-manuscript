import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

namespace MixedRecords
open Std Lean.Grind

theorem twoMax (a b c : Nat)
    (h : max a b = max b c ∧ max b c = max a c) :
    (max a b - a) + (max a b - c) + min a (min b c) = b := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem allShort (i w b l : R)
    (h : i+2*w<2 ∧ 2*(b+l) < 2-i-w) :
    i+w+2*b+2*l<2 := by grind

theorem combine (i w d r b l z p K U S : R)
    (hd : d=2-i-2*w ∧ 0 ≤ p ∧ 0 ≤ z)
    (hs : 6*S ≤ -14*b+4*l+2*r-z-4+3*(i+w)-i-r)
    (g : 2*U ≤ 2*(b-p)+S+K-l) :
    12*U ≤ 6*K-2*d-w+r-2*b-2*l := by grind

theorem small (d w r K F U : R)
    (h : 0<d ∧ 0 ≤ r ∧ r ≤ w ∧ 6*F<2*d+w)
    (k : K ≤ 0 ∨ 2*K ≤ 2*F-r)
    (g : 12*U ≤ 6*K-2*d-w+r) : U < 0 := by grind

theorem large (d w b l F U : R)
    (h : 0<d ∧ 0 ≤ w ∧ 6*F<2*d+w ∧ d+w ≤ 2*(b+l))
    (g : 2*U ≤ F-b-l ∨ 2*U ≤ -b-l) : U < 0 := by grind

theorem early (i w d J p t v K : R)
    (h : 2*J=2-i ∧ d=2-i-2*w ∧ p=i-1 ∧ J-t ≤ v)
    (g : 2*K ≤ 2*(i-6*J-p-t-v)+9*w) :
    2*K ≤ 2-5*w-7*d ∧ 6*K-2*d-w ≤ 23*i+30*w-40 := by grind

theorem late (i w d K : R)
    (h : d=2-i-2*w ∧ K ≤ i+3*w-2) :
    6*K-2*d-w ≤ 8*i+21*w-16 := by grind

theorem interval (i w : R)
    (h : 0 ≤ i ∧ 0 ≤ w ∧ i ≤ 2) :
    (23*(i+w)<27 ∨ i+2*w<2 ∧ (i ≤ 1 ∨ 23*i+30*w<40 ∨ 8*i+21*w<16)) ↔
    (23*i ≤ 8 ∧ 23*(w+i)<27 ∨
      8 ≤ 23*i ∧ 4*i ≤ 5 ∧ i+2*w<2 ∨
      5 ≤ 4*i ∧ 27*i ≤ 40 ∧ 23*i+30*w<40 ∨
      40 ≤ 27*i ∧ 8*i+21*w<16) := by grind (splits := 80)

theorem junctions :
    23*(5/4:Rat)+30*(3/8)=40 ∧
    23*(40/27:Rat)+30*(16/81)=40 ∧ 8*(40/27:Rat)+21*(16/81)=16 ∧
    5/4-(6/5:Rat)=1/20 ∧
    (8:Rat)/21-3/8=1/168 := by decide +kernel

end MixedRecords
