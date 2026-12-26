import Std
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeCellGeometry

theorem direct_walk {c D m : Int} (pos : 0 < c) 
    (top : D+4*c < 2*m) (tail : m+2*c < D) :
    D+4*c < 2*m ∧ m+2*c < D ∧ 6*c < D ∧ 8*c < D := by omega

theorem full_anchor_walk {c D m : Int} (pos : 0 < c) (size : 24*c < D)
    (lower : 9*D ≤ 20*m) (gap : m+12*c < D) :
    D+8*c < 3*m ∧ m+8*c < D ∧ 16*c < D ∧ 24*c < D+m := by omega

theorem last_group_walk {c D m : Int}  (size : 24*c < D)
    (lower : D ≤ m+12*c) (switch : 2*m ≤ D+4*c) :
    D+10*c < 3*m ∧ m+10*c < D ∧ 20*c < D ∧ 30*c < D+m := by omega

theorem early_exit {c D m K J z t E : Int}  (size : 24*c < D)
    (lower : D ≤ m+12*c) (switch : 2*m ≤ D+4*c)
    (large : D-K-6*c+2*z ≤ t) (cut : 0 ≤ z)
    (cost : J ≤ 8*c-z)
    (expansion : E=m-K+2*c+z) (small : K ≤ m) :
    E+J-t < 6*c ∧
    D+(J-t)+4*c < (m-t)+2*m ∧ m+E+(J-t)+2*c < D ∧
    E+2*(J-t)+6*c < D ∧ 2*E+3*(J-t)+8*c < D+m-t := by omega

theorem remaining_farey {c D m K z t : Int}
    (small : t < D-K-6*c+2*z) (large : 6*c-z < t) :
    m-t < m-6*c+z ∧ t+K-z-(D-m) < m-6*c+z := by omega

theorem joint_directions {c b r d L W N H : Int}
    (len : H=d+L-2*r+2*b) (pairs : d+L-2*r-c ≤ N)
    (height : W=4*c-2*r) (loss : b ≤ c) :
    H-N ≤ 3*c ∧ W+H-N-H ≤ 5*c-d-L := by omega

theorem two_flat_range {c D m d : Int} (pos : 0 < c) (size : 24*c < D)
    (total : d+2*m ≤ 2*D) (upper : 100*m=99*D-176*c) :
    16*c < D-2*d ∧ 4*m > 3*D := by omega

#print axioms direct_walk
#print axioms full_anchor_walk
#print axioms last_group_walk
#print axioms early_exit
#print axioms remaining_farey
#print axioms joint_directions
#print axioms two_flat_range
end PrimeCellGeometry
