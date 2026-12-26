import QuarticDepth
import JointMasks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

namespace DepthGain
open Std Lean.Grind TernarySignedDeletion

theorem derivative_identity {R : Type} [CommRing R] (char : (3:R)=0)
    (t B C y c : R) :
    y*(4*t*y^3+2*B*y+C)-(t*y^4+B*y^2+C*y+B*c^2)=(y^2-c^2)*B := by
  have h := congrArg (fun z => z*t*y^4) char
  grind

/-- The denominator can be small. Work with lifts throughout the shift. -/
theorem lifted_shift (v j E : Nat) (hv : 2 ≤ v) (he : E < (v+3)/4)
    (hj : j < (v+3)/4+E) :
    let k := (v-j)/2
    0 < k ∧ j < v-k ∧ 2*(v-k) ≥ v+j ∧ k+2*j ≤ v+j := by
  dsimp
  omega

theorem product_remainder {R : Type} [CommRing R] (G B u v D F : R) :
    (G+u*D+u^2*F)*B^2-G*B*(B+v)-(u*D*B-G*v)*(B+v) =
      u^2*F*B^2-u*D*B*v+G*v^2 := by grind

theorem half_precision (v j E m C : Nat) (hv : 2 ≤ v)
    (hy : j ≤ m+E) (need : C ≤ (v+3)/4+j-(m+E)) :
    2*C ≤ v := by omega

/-- E and F are the two capped valuations of linear twists.
    K is the derivative precision beyond 2j. W measures the quadratic
    coefficient, m is the available root precision and C the precision
    of the one chosen residue condition on the other axis. -/
theorem quarter (v j K E F W m C : Nat) (hv : 2 ≤ v)
    (hk : K=(v-j)/2) (hj : j < (v+3)/4+E)
    (one : K+j ≤ W+m)
    (two : K+2*j ≤ W+2*m)
    (four : K+2*j ≤ F+4*m)
    (square : W ≤ F+2*C)
    (sharp : j ≤ 2*E ∨ W ≤ F+E+C)
    (forced : j ≤ E+C) :
    (v+3)/4+j ≤ E+F+m+C := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem closest (a b c d t W K : R)
    (h : t+a+b+c ≤ W) (hp : K ≤ t+a+b+c+d) :
    K ≤ W+d := by grind

theorem all_four (a b c d t K : R)
    (h : a ≤ d ∧ b ≤ d ∧ c ≤ d) (hp : K ≤ t+a+b+c+d) :
    K ≤ t+4*d := by grind

theorem fourth_budget (x L t r k A U V e b g : R)
    (hx : 1 ≤ 7*x ∧ 51*x ≤ 8)
    (hr : 0 ≤ r ∧ r+2*t ≤ L) (ht : 0 ≤ t)
    (hk : Cap x L t k) (small : k ≤ 2*x)
    (old : L ≤ 6*A)
    (hU : 4*t+r ≤ 4*U)
    (hV : (L ≤ 4*x ∧ L ≤ 4*V) ∨ (4*x ≤ L ∧ x ≤ V))
    (size : e ≤ -3+3*x+b+L-g-2*A ∧ e ≤ -3+3*x+b+L-g-2*U ∧
      e ≤ -3+3*x+b+L-g-2*V) :
    r ≤ 4*x ∧ 2*e ≤ 2*(-3+3*x+b+L-g-2*t)-r ∧
    3*e ≤ 3*(-3+3*x+b+L-g)-L ∧
    ((L ≤ 4*x ∧ 2*e ≤ 2*(-3+3*x+b+L-g)-L) ∨
      (4*x ≤ L ∧ e ≤ -3+3*x+b+L-g-2*x)) := by
  unfold Cap at hk
  grind

theorem capped_new (x A a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b ≤ A) (le : A ≤ x) : a ≤ x ∧ b ≤ x := by grind

theorem keep_depth (x L t B u v w h c a y : R)
    (ann : 2*a ≤ 2*(x-u-v)+B) (mids : c ≤ 4*x-h)
    (bad : w ≤ 2*h) (bound : 2*y ≤ 2*(-L+t+a+c+v)-(1+x-L-u)+w)
    (inactive : 0 ≤ u) : 2*y ≤ 9*x-1+B-L+2*t := by grind

theorem screening (x b l z r k L t c : R)
    (hx : 51*x+100000000*c ≤ 8) (hc : 0 < c)
    (hx0 : 1 ≤ 7*x) (hl : 0 ≤ l) (hz : 0 ≤ z) (hb : z ≤ 2*b) (hr : z ≤ r)
    (hL : r + 2*t ≤ L) (ht : 0 ≤ t)
    (hk : Cap x L t k) (keep : 2*b+l+k ≤ 2*x+z+2*c) :
    r ≤ 2*k ∧ b+l ≤ 2*x+2*c ∧ b ≤ 2*x ∧
    1+x+4*b-z+2*l < 2 ∧ 2*(1+x)+2*b < 4 ∧ 2*x+l-1 ≤ -2*c := by
  unfold Cap at hk
  grind

theorem remainder_range (x L t k v : R) (hx : 1 ≤ 7*x ∧ 51*x ≤ 8)
    (h : v ≤ L ∧ v ≤ 3*(L-2*t)) (ht : 0 ≤ t)
    (early : 5*L ≤ 4 ∨ 15*(L-2*t) ≤ 4)
    (cap : Cap x L t k) (small : k ≤ 2*x) :
    1+x+v < 2 ∧ 3*(L-2*t) ≤ 12*x ∧ L-2*t ≤ 9*x-1 := by
  unfold Cap at cap
  grind

end DepthGain
