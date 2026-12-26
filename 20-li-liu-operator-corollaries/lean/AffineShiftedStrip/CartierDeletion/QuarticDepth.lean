import AffineShiftedStrip.CartierDeletion.TraceBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace AffineShiftedStrip.CartierDeletion
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- Cleared derivative. The third-degree term cancels identically. -/
theorem cleared (H r u c t y : R) :
    t*(y^2-c^2)^2 - (2*H^2*y-H*(r+u))*(y^2-c^2)
      + (r-H*(y-c))*(u-H*(y+c))*(2*y) =
    t*y^4+(-2*t*c^2-H*(r+u))*y^2+
      2*(r*u+H*c*(u-r))*y+t*c^4-H*(r+u)*c^2 := by
  grind

/-- A translation leaves the quadratic coefficient fixed in characteristic three. -/
theorem invariant_coefficient (char : (3:R)=0) (t B C E y a : R) :
    t*(y+a)^4+B*(y+a)^2+C*(y+a)+E =
    t*y^4+4*t*a*y^3+B*y^2+(4*t*a^3+2*B*a+C)*y+(t*a^4+B*a^2+C*a+E) := by
  have h := congrArg (fun z => 2*z*t*a^2*y^2) char
  grind

theorem pair_coefficient (a b c d y : R) :
    (y+a)*(y+b)*(y+c)*(y+d) =
      y^4+(a+b+c+d)*y^3+(a*b+a*c+a*d+b*c+b*d+c*d)*y^2+
      (a*b*c+a*b*d+a*c*d+b*c*d)*y+a*b*c*d := by
  grind

/-- At depth at least two, an imposed residue class does not change the
    quotient phase once it contains the stationary pair. -/
theorem bilinear_translate (B m n x y a b : R) (hm : B*m+b=0) (hn : B*n+a=0) :
    B*((m+x)*(n+y))+a*(m+x)+b*(n+y) =
    B*m*n+a*m+b*n+B*x*y := by
  have h := congrArg (fun z => z*y) hm
  have k := congrArg (fun z => z*x) hn
  grind

theorem shift_window (v j : Nat) (hv : 2 ≤ v) (hj : 3*j ≤ v) :
    let k := (v-j)/2
    0 < k ∧ j < v-k ∧ 2*(v-k) ≥ v+j ∧ k+2*j ≤ v := by
  dsimp
  omega

/-- When j is large the two bounds j-u and j-L cover the same required cost. -/
theorem forced_class (u j E L g : Nat) (he : E < g) (hj : g+E ≤ j)
    (hy : E=u+L) :
    g ≤ min (j-u) (j-L) ∧ g+u ≤ g+E := by omega

theorem sixth_shift (v j E : Nat) (hv : 2 ≤ v) (he : E < (v+5)/6)
    (hj : j < (v+5)/6+E) :
    let k := (v-j)/2
    3*j ≤ v ∧ (v+5)/6 ≤ (k+1)/2+E ∧ 2*((v+5)/6+j) ≤ v+2*E := by
  dsimp
  omega

theorem fifth_shift (v j : Nat) (hv : 2 ≤ v) (hj : 5*j < v) :
    let k := (v-j)/2
    v ≤ 5*((k+2*j+1)/2) ∧ 2*((v+4)/5) ≤ v := by
  dsimp
  omega

theorem capped_distance (k j B E m L : Nat)
    (hd : k+2*j ≤ B+2*m) (he : B ≤ E+2*L) :
    (k+1)/2+j ≤ m+E+L ∧ (k+2*j+1)/2 ≤ m+E+L := by
  omega

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem two_nearest (a b c d t w k : R)
    (hc : c ≤ d) (h : t+a+b ≤ w) (hp : k ≤ t+a+b+c+d) :
    k ≤ w+2*d := by grind

theorem total_budget (x L t r k D : R) (hx : 1 ≤ 7*x) (hx' : 58*x ≤ 9)
    (ht : 0 ≤ t) (hr : r+2*t ≤ L) (hk : Cap x L t k) (small : k ≤ 2*x)
    (hD : 2*D ≤ 3*(L-2*t)) :
    r ≤ 4*x ∧ D ≤ 6*x ∧ L-2*t ≤ 9*x-1 := by
  unfold Cap at hk
  grind

theorem shared_budget (x s cost : R) (hx : 58*x ≤ 9)
    (hs : s=1+x) (hc : 2*cost ≤ s) : cost < 1 := by grind

theorem two_bounds (x b g L t r z e G W : R)
    (h : L ≤ 6*G) (h' : 5*t+r-z ≤ 5*W)
    (first : e ≤ b-g+6*x-3*(1+x)+L-2*G)
    (second : e ≤ b-g+6*x-3*(1+x)+L-2*W) :
    5*e ≤ 5*(-3+3*x+b+L-2*t-g)-2*r+2*z ∧
    3*e ≤ 3*(-3+3*x+b+L-g)-L := by grind

theorem length_profile (s u t C : R) (hu : 2*u ≤ 2*s+t) (hC : C=2*s-u) :
    2*s ≤ 2*C+t := by grind

end AffineShiftedStrip.CartierDeletion
