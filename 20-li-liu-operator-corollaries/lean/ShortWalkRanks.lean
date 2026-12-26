import Std
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeCellGeometry

theorem path_cost {n d j H p z : Int} (degree : 2*j-H ≤ d)
    (walk : n+3*d ≤ p+6*j-z) (ends : p ≤ 2*n) :
    z ≤ n+3*H := by omega

theorem reduced_endpoints {i k z g H A j : Int}
    (order : i ≤ k) (one : j ≤ i+k)
    (grid : 3*H < g) (volume : 3*H+2*z-A < g+j) :
    3*H+i < g+k ∧ 3*H+2*z-A-i < g+k := by omega

theorem unit_walks {n d j H w z A r : Int} (deg : 2*j-H ≤ d)
    (paths : n+3*d ≤ n+r+3*j) (rep : r ≤ 0 ∨ r ≤ 2*w-A)
    (height : w ≤ z) (gap : H < j) (area : 2*z-A < 3*(j-H)) :
    False := by omega

theorem primitive_pair {i k z g H A j : Int}
    (order : i ≤ k) (two : 2*j ≤ i+k)
    (grid : 2*H < g) (volume : 2*H+2*z-A < g+2*j) :
    2*H+i < g+k ∧ 2*H+2*z-A-i < g+k := by omega

theorem shortest_multiple {g w r : Int} 
    (divisor : r+g ≤ w) : r ≤ w-g := by omega

theorem reverse_budget {n h u E p e v x H : Int}
    (raw : n < h-2*u) (loss : E ≥ 0) (supp : p ≥ 0) (excess : x ≥ 0)
    (row : H ≤ 2*u+2*v-E-e-p-x) :
    n-u+E+2*p+x+3*H < h-3*u+3*(2*u+2*v-e) := by omega

theorem reverse_zero {n h u E p e x H a b g : Int}
    (raw : n < h-2*u) (loss : E ≥ 0) (supp : p ≥ 0) (excess : x ≥ 0)
    (row : H ≤ u+a+b-g-E-2*e-2*p-x) :
    n-u+E+2*p+x+3*H < h-3*u+3*(u+a+b-g-2*e) := by omega

theorem raw_envelope {n h u e : Int} (raw : n < h-2*u) :
    n+2*(u-e) < h-2*e := by omega

#print axioms path_cost
#print axioms reduced_endpoints
#print axioms unit_walks
#print axioms primitive_pair
#print axioms shortest_multiple
#print axioms reverse_budget
#print axioms reverse_zero
#print axioms raw_envelope
end PrimeCellGeometry
