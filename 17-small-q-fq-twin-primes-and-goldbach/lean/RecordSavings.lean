import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

namespace RecordSavings
open Std Lean.Grind

theorem commonPart (d e h : Nat) :
    min (2*max d e) h - min (2*d) h ≤ 2*(max d e-d) := by omega

theorem restriction (e h d : Nat) :
    min (2*max d e-2*d) (h-min (2*d) h) =
      min (2*max d e) h - min (2*d) h := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem third (x L r k c : R)
    (hx : 23*x+10000*c ≤ 4 ∧ 0 ≤ c ∧ L ≤ 1+x)
    (hk : 3*k ≥ 3-6*x-L+r ∧ k ≤ 2*x+2*c) :
    r ≤ k ∧ 10*x-1-3*k ≤ 17*x-3-r ∧
    15*x-1+2*r-6*k-L ≤ 28*x-6 := by grind

theorem other (x L t r k c : R)
    (h : 0 ≤ c ∧ r ≤ L-2*t ∧ 0 ≤ t ∧ k ≤ 2*x+2*c)
    (hk : k=L-t ∨ 2*k=2*x+L-2*t) :
    r ≤ k+2*c ∧ L-2*t ≤ 2*x+4*c := by grind

theorem discard (x b j p z l k c L : R)
    (hr : z ≤ k+2*c ∧ 0 ≤ p ∧ 0 ≤ l ∧ 0 ≤ c)
    (h : 2*b+2*p+l+k ≤ 2*x+z+2*c ∧ j ≤ b ∧ l ≤ b)
    (ht : L=2*x-2*j+8*c) :
    0 ≤ L ∧ b+p ≤ x+2*c ∧ b+l ≤ 2*x+4*c ∧
    2*x-2*b-2*p+z-l-k-L+2*(b-j) ≤ -6*c := by grind

theorem projected (g u a L s v : R)
    (h : u ≤ g ∧ u ≤ L+a ∧ 0 ≤ v ∧ s-g ≤ v) :
    s ≤ 2*v+2*g-u ∧ 2*s-L-a ≤ 2*v+2*g-u := by grind

theorem fee (x c j p s a T W : R)
    (h : 23*x+10000*c ≤ 4 ∧ 0 ≤ c ∧ 0 ≤ j ∧ 0 ≤ p)
    (hs : 4-10*j ≤ 5*s ∧ 2*T ≤ 2-2*j+2*p-a)
    (hw : s ≤ W ∧ 2*s-(2*x-2*j+8*c)-a ≤ W) :
    40*(T-W-j-p) ≤ -1 := by grind

theorem discount (j k b v w : R)
    (h : b ≤ j+k ∧ 0 ≤ j ∧ 0 ≤ k)
    (hs : (v=j ∨ 40*v=1) ∧ 0 ≤ v ∧ (w=k ∨ 40*w=1) ∧ 0 ≤ w) :
    2*b ≤ 2*(v+w) ∨ 1 ≤ 40*(v+w) := by grind

theorem crowded (x m d G L C u v t : R)
    (h : 0 ≤ m ∧ m ≤ x ∧ 0 ≤ d ∧ 0 ≤ G ∧ 4*x ≤ m+d+G ∧ 0 ≤ L ∧ L ≤ x)
    (hu : u=x-L ∨ u=m) (hv : v=x-L ∨ v=m+d) (ht : t=x ∨ t=m+d)
    (p : 2*u+2*v ≤ C) (q : m+t ≤ C) :
    m+d+G+3*x-2*L ≤ 2*C+2*G+d := by grind

theorem genericCost (x m d G L C w s eta b u bad v : R)
    (h : w=m+d+G ∧ 1+x-L-u-v ≤ w ∧ 0 ≤ u ∧ 0 ≤ bad)
    (hc : m+d+G+3*x-2*L ≤ 2*C+2*G+d)
    (hs : 2*s ≤ 2*(-3+8*x-L+eta+2*b-C-G-u)+bad-v-d) :
    2*s ≤ 2*(-3+4*x+eta+2*b)+bad-(1-4*x-L) := by grind

theorem face :
    (7/41:Rat) < 4/23 ∧ (4/23:Rat) < 9/50 ∧
    29*(4/23:Rat)>5 ∧ 5*(4/23:Rat)<1 ∧
    (63/23:Rat)-2*57/23+3-4*4/23-2/23=0 ∧
    1-4*(4/23:Rat)-4/23=3/23 ∧
    4-23*(1739/10000:Rat)=3/10000 := by decide +kernel

end RecordSavings
