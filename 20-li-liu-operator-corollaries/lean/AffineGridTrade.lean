import Std
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeCellGeometry

/-- Exponents use the common positive scale c. -/
theorem diagonal_balance {c t d H z a b r : Int}
    (slot : 5*b=2*c) (height : a=2*c-t+2*b)
    (loss : 15*H=4*c+300*d) (paths : 15*z=26*c-15*t+420*d)
    (rep : r=2*z-a-b) :
    3*(4*b-(z-2*b+H+4*r))=15*t-2*c-816*d := by omega

theorem meeting_point {c t d : Int}
    (area : 2*c+816*d ≤ 15*t) (balance : 9*t+3*d ≤ 2*c) :
    2463*d ≤ 4*c := by omega

theorem optimal_under_contact {c t d s : Int}
    (area : 2*c+816*d ≤ 15*t)
    (first : 2*c-3*d+3*t ≤ 24*s)
    (second : 2*c-3*d ≤ 18*s) : 91*c ≤ 821*s := by omega

theorem budget_truncation {n h a b v l p x H c E u : Int}
    (raw : n < h-2*u) (initial : c=n-u+E)
    (cost : H ≤ 2*u+2*v-E-a-p-2*l-x)
    (e : E ≥ 0) (edges : l ≥ 0) (excess : x ≥ 0)
    (vbound : 2*v-a ≤ b) :
    c+2*p+x+2*H < h-3*u+2*(2*u+b) := by omega

theorem coupled_gain {n h z V H z' R l delta : Int}
    (old : n+2*H < z) (cap : H ≤ h-delta)
    (clip : V ≤ 2*R-l-delta) (new : z' ≤ n+3*H+4*V) :
    z' < z+h+8*R-4*l-5*delta := by omega

theorem band_trade {t d g s : Int}
    (dual : 6*g+17*d ≤ 2*t) (width : s ≤ g)
    (twice : t+21*d ≤ 4*s) : 97*d ≤ t := by omega

theorem small_prefix {a L g u J : Int}
    (atom : g+u-L ≤ a) (pair : 2*a+J ≤ L) :
    J+2*u ≤ 3*L-2*g := by omega

theorem pair_group {a x y L g : Int}
    (first : a+x ≤ L) (second : a+y ≤ L) (gap : 2*L-2*a < g) :
    x+y < g := by omega

theorem backward_contact {c t delta a b u v g h H z : Int}
    (scale : 3*g=2*c-3*delta) (height : h=2*c-t-g)
    (packing : a+4*b=2*c) (raw : h-2*u=4*a)
    (trigger : h+5*u=2*c-t+a-2*b) (expansion : v=a+b-g)
    (loss : H=u+2*v) (paths : z=h-3*u+3*H) :
    276*(3*a-3*H-2*z+2*c-t+b)=975*t-188*c-6333*delta := by omega

theorem equal_slopes {c t delta : Int}
    (left : 6333*delta=975*t-188*c) (right : 816*delta=15*t-2*c) :
    77845*t=15638*c ∧ 46707*delta=58*c := by
  constructor
  · apply Int.eq_of_mul_eq_mul_left (a := 9) (by decide)
    grind
  · grind

#print axioms diagonal_balance
#print axioms meeting_point
#print axioms optimal_under_contact
#print axioms budget_truncation
#print axioms coupled_gain
#print axioms band_trade
#print axioms small_prefix
#print axioms pair_group
#print axioms backward_contact
#print axioms equal_slopes
end PrimeCellGeometry
