import Std
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeCellGeometry

theorem forced_cell {c k nodes : Int} (first : nodes+k ≤ 122*c)
    (second : 126*c ≤ nodes+2*k) (third : nodes+3*k ≤ 130*c) :
    k=4*c ∧ nodes=118*c := by omega

theorem forced_size {c m r : Int} (bound : m ≤ 32*c)
    (edge : r+m+18*c ≤ 126*c) (pair : 148*c ≤ r+2*m+8*c) :
    m=32*c ∧ r=76*c := by omega

theorem projected_determinant {c a r v : Int}
    (triple : a=3*18*c) (area : v=2*68*c-72*c)
    (rep : r ≤ v-a) : r ≤ 10*c := by omega

theorem rows_supported {c r N k : Int}
    (size : 90*c ≤ r+N) (width : N ≤ 32*c)
    (project : r+54*c ≤ 52*c+3*18*c+10*c)
    (rows : 76*c ≤ r+k) :
    58*c ≤ r ∧ r ≤ 62*c ∧ 14*c ≤ k := by omega

theorem incidence_root {c d r l m k : Int}
    (degree : 28*c ≤ d) (rep : r ≤ 10*c)
    (paths : 2*d ≤ m+2*l) (edges : m+l ≤ d+r)
    (pair : 2*(m+l) ≤ d+2*m+k) : 8*c ≤ k := by omega

theorem strip_contact {w u e x : Int} (uval : 915*u=40*x)
    (wval : 915*w=32*x) (eval : 305*e=4*x) :
    45*(w+u)=4*x-35*e ∧ 305*(w+u)=24*x := by omega

theorem endpoint_comparison {x mu old : Int} (newval : 244*mu=149*x)
    (prev : 2908*old=1777*x) : 88694*(old-mu)=37*x := by omega

#print axioms forced_cell
#print axioms forced_size
#print axioms projected_determinant
#print axioms rows_supported
#print axioms incidence_root
#print axioms strip_contact
#print axioms endpoint_comparison
end PrimeCellGeometry
