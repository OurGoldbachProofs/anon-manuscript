import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000

namespace StrictDepth
open Std Lean.Grind

theorem strong (v j k a : Nat) (hv : 2 ≤ v) (hk : v ≤ 2*k+j+1)
    (hk' : k ≤ a) (hj : k+j ≤ 2*a) :
    101*v+100 ≤ 400*a ∨ ((v=3 ∨ v=4 ∨ v=7) ∧ (v=7 → 2 ≤ j)) := by
  have : v ≤ 3*a+1 := by omega
  by_cases h : 8 ≤ v
  · omega
  · omega

theorem leading (v j K E F W m C a : Nat) (hv : 2 ≤ v)
    (hk : K=(v-j)/2) (hE : 400*(E+F) < 101*v+100)
    (one : K+j ≤ W+m) (two : W=v ∨ K+2*j ≤ W+2*m)
    (sharp : W ≤ F+E+C) (forced : j ≤ E+C) (fixedY : j ≤ E+m)
    (cost : j+a=m+C+E+F) :
    101*v+100 ≤ 400*a ∨ ((v=3 ∨ v=4 ∨ v=7) ∧ (v=7 → 2 ≤ j)) := by
  rcases two with h|h
  · omega
  · exact strong v j K a hv (by omega) (by omega) (by omega)

theorem internal (v j K E F W m C a : Nat) (hv : 2 ≤ v)
    (hk : K=(v-j)/2) (hE : 400*(E+F) < 101*v)
    (one : K+j ≤ W+m) (four : K+2*j ≤ F+4*m)
    (square : W ≤ F+2*C) (low : j ≤ 2*E)
    (cost : j+a=m+C+E+F) :
    101*v ≤ 400*a := by
  have hb : 5*K+2*j ≤ 8*a := by omega
  have hc : 5*v ≤ 16*a+j+5 := by omega
  by_cases h : 11 ≤ v
  · omega
  · have hs : v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 := by omega
    rcases hs with h|h|h|h|h|h|h|h|h <;> subst v <;> omega

theorem internalHigh (v j k a E : Nat) (hv : 2 ≤ v) (hk : v ≤ 2*k+j+1)
    (hk' : k ≤ a) (hj : k+j ≤ 2*a) (high : 2*E < j)
    (nonunit : j=0 ∨ 0 < E) (h : j ≤ a+E) : 101*v ≤ 400*a := by
  have : v ≤ 3*a+1 := by omega
  omega

theorem safe (v j E : Nat) (hv : 2 ≤ v) (he : 400*E < 101*v+100)
    (hj : 400*j < 101*v+100+400*E) :
    let k := (v-j)/2
    j < v ∧ j < v-k ∧ 2*(v-k) ≥ v+j ∧ 101*v+100 ≤ 200*v := by
  dsimp
  omega

theorem forcedTwist (v j a K : Nat) (_h : (v=3 ∨ v=4 ∨ v=7) ∧ 0 < j)
    (ha : j ≤ a) (hb : K ≤ a) (hc : v ≤ 2*K+j+1) :
    101*v+100 ≤ 400*(a+1) := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem cap (x L t d k r : R) (nonneg : r+2*t ≤ L ∧ 0 ≤ d ∧ 0 ≤ r)
    (len : L ≤ 1+x ∧ 3*t ≤ L+d) (small : 1000*x ≤ 167)
    (third : k=1-2*x-t+d) :
    2*k ≥ 1-5*x+r ∧ 100*(10*x-1-3*k) < -1 ∧
      100*(15*x-1+2*r-6*k-L) < -1 := by grind

theorem both (j k p q o b c e : R)
    (sizes : j+k=b+o ∧ 0 ≤ o ∧ 0 ≤ k ∧ 0 ≤ p)
    (du : c ≤ j+p ∧ e ≤ k+p) (rc : q ≤ 2*o) :
    -k-6*o+3*q-6*p+e ≤ 0 ∧ -2*b-2*o-12*p+2*(c+e) ≤ 0 := by grind

theorem slot (j p v t d : R)
    (span : t ≤ 1-j+p ∧ 2*j+v+d=4) (size : v ≤ 3) : t-d ≤ j+p := by grind

theorem mask (x L t k z b p l c : R) (hl : z+2*t ≤ L)
    (nonneg : 0 ≤ p ∧ 0 ≤ l ∧ 0 ≤ c)
    (dep : k=L-t ∧ 0 ≤ t ∨ 2*k=L-2*t+2*x)
    (keep : 2*b+2*p+l+k ≤ 2*x+z+2*c) (hz : z ≤ 2*b) :
    b+p ≤ x+2*c ∧ L-2*t ≤ 2*x+4*c := by grind

theorem boundary :
    let x := (1:Rat)/6+1/12000000000
    1/6 < x ∧ 2+2*x=7/3+1/6000000000 ∧
    10000000000*(1-6*x)+6=100000000000*(1/100000000000:Rat) ∧
    (3:Rat)/4-11/16=1/16 := by decide +kernel

end StrictDepth
