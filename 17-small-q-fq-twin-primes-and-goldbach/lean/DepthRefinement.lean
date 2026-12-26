import FiberWalk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000

namespace DepthRefinement
open Std Lean.Grind FiberGain

/-- The sharp digit bound, before treating the conductor-four residue. -/
theorem extra (v j K E F W m C : Nat) (hv : 2 ≤ v)
    (hk : K=(v-j)/2) (hj : j < v/4+1+E) (hE : E ≤ v/4)
    (one : K+j ≤ W+m)
    (two : K+2*j ≤ W+2*m)
    (four : K+2*j ≤ F+4*m)
    (square : W ≤ F+2*C)
    (sharp : j ≤ 2*E ∨ W ≤ F+E+C)
    (forced : j ≤ E+C) (fixY : j ≤ E+m) :
    v/4+1+j ≤ E+F+m+C ∨
      (v=4 ∧ j=1 ∧ E=0 ∧ F=0 ∧ W=1 ∧ m=1 ∧ C=1) := by
  by_cases h : v ≤ 7
  · by_cases h4 : v=4
    · subst v
      omega
    · omega
  · omega

theorem shift (v j E : Nat) (hv : 2 ≤ v) (he : E ≤ v/4)
    (hj : j < v/4+1+E) :
    let k := (v-j)/2
    0 < k ∧ j < v-k ∧ 2*(v-k) ≥ v+j ∧ k+2*E ≤ v ∧ 2*(v/4+1) ≤ v := by
  dsimp
  omega

theorem residue (v j E F m C : Nat)
    (h : v=4 ∧ j=1 ∧ E=0 ∧ F=0 ∧ 2 ≤ m ∧ 1 ≤ C) :
    v/4+1+j ≤ E+F+m+C := by omega

theorem fraction {R : Type} [CommRing R] (u y a b H l t : R)
    (left : 2*u*a=(u-l)*(u-t)) (right : -2*u*b=(-u-l)*(-u-t)) (i : 2*u*H=1) :
    (y-l)*(y-t) = y^2-u^2+a*(y+u)+b*(y-u) := by
  have h := congrArg (fun z => H*z) left
  have g := congrArg (fun z => H*z) right
  grind

theorem expansion {R : Type} [CommRing R] (b p z u : R) (inv : b*u=1) :
    (b+p*z)*(u-p*z*u^2+(p*z)^2*u^3) = 1+(p*z)^3*u^3 := by grind

theorem digit {R : Type} [CommRing R] (A B C z w i j : R)
    (h : z*i=1) (k : (z+w)*j=1) :
    (A*(z+w)^2+B*(z+w)+C*j)-(A*z^2+B*z+C*i) =
    w*(2*A*z+B-C*i*j)+A*w^2 := by grind

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem screen (x b l z r k L t c p : R) (hx : 6*x+1000000*c ≤ 1) (hc : 0 < c)
    (hx0 : 1 ≤ 7*x) (hl : 0 ≤ l) (hz : 0 ≤ z) (hb : z ≤ 2*b) (hr : z ≤ r)
    (hL : r+2*t ≤ L ∧ L ≤ 1+x) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hk : Cap x L t k) (keep : 2*b+2*p+l+k ≤ 2*x+z+2*c) :
    r ≤ 2*k ∧ b+l ≤ 2*x+2*c ∧ 4*(b+p) < 1 ∧
    1+x+4*b-z+2*l < 2 ∧ 2*(1+x)+2*b < 4 ∧ 2*x+l-1 ≤ -2*c := by
  unfold Cap at hk
  grind

theorem lengths (x L t k v : R) (hx : 1 ≤ 7*x ∧ 6*x < 1)
    (h : v ≤ L ∧ v ≤ 3*(L-2*t)) (ht : 0 ≤ t ∧ L ≤ 1+x)
    (early : 6*L ≤ 5 ∨ 18*(L-2*t) ≤ 5)
    (cap : Cap x L t k) (small : k ≤ 2*x) :
    1+x+v < 2 ∧ L-2*t ≤ 4*x := by
  unfold Cap at cap
  grind

theorem balanced (j b p l r n a v : R)
    (mask : j ≤ b ∧ 4*(b+p) < 1 ∧ r ≤ 2*(l+p))
    (slot : 4*v ≤ 11) (span : n ≤ 2-2*l-2*j+r ∧ 2*a ≤ n) :
    2*j+v+a < 4 := by grind

theorem low (x b z k c p : R) (hx : 0 ≤ x ∧ 7*x ≤ 1)
    (small : 0 < c ∧ 1000000*c ≤ 1)
    (hp : 0 ≤ p) (dep : z ≤ 2*b) (gain : z ≤ k ∨ z+2*x ≤ 2*k)
    (keep : 2*b+2*p+k ≤ 2*x+z+2*c) :
    4*(b+p)<1 := by grind

end DepthRefinement
