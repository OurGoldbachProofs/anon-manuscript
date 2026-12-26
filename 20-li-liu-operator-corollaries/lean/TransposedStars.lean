import Std
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeCellGeometry

/-- Integer coordinates for exponents after clearing a common denominator. -/
theorem denominator_pair_gain {d r l m k : Int}
    (mass : 2*d ≤ m+2*l)
    (cap : m+l ≤ d+r)
    (pairs : 2*(m+l) ≤ d+2*m+k) :
    d-2*r ≤ k := by omega

theorem many_rows {d l r b w z a m : Int}
    (mass : 2*d ≤ m+2*l)
    (rot : d+l ≤ 2*w-a-b+2*b+z-w)
    (up : w ≤ z) (cost : r=2*z-a-b) (gap : r+2*b < 2*d) :
    0 < m := by omega

theorem lower_ray {w z a b H d l r m : Int}
    (deg : 2*b-H ≤ d) (up : w ≤ z) (height : r=2*w-a-b)
    (mass : 2*d ≤ m+2*l) (rep : m+l ≤ d+r)
    (rot : d+l ≤ r+2*b+z-w) : 2*b-H-2*z+a ≤ 0 := by omega

/-- Reversing an incidence uses actual occupied centres. -/
theorem star_energy {n d s k c d' : Int}
    (cover : n+d ≤ s+2*k) (images : c ≤ n)
    (energy : s+2*k-c ≤ d') : d ≤ d' ∧ s-d' ≤ n-2*k := by omega

theorem next_rank_budget {n d z s k b c d' z' K : Int}
    (old : n+4*b-2*d ≤ z) (rich : K ≤ k)
    (cover : n+d ≤ s+2*k) (images : c ≤ n)
    (energy : s+2*k-c ≤ d') (paths : z' ≤ s+4*b-2*d') :
    z' ≤ z+d-2*K := by omega

theorem star_grid {m w g b k n : Int}
    (rows : m+2*k ≤ n+b) (grid : n ≤ w-g) (dense : b ≤ 2*k) :
    m ≤ w-g := by omega

theorem clip_root {k b m : Int} (bound : m+k ≤ b) :
    k+m ≤ b := by omega

theorem rare_fixed_label {d b p r : Int}
    (gap : r+p < b) : r+(d-b+p) < d := by omega

theorem second_rank_substitution {z d a b r K Z : Int}
    (rep : r=2*z-a-b) (root : K=d-2*r) (next : Z=z+d-2*K) :
    Z=9*z-d-4*a-4*b := by omega

#print axioms denominator_pair_gain
#print axioms many_rows
#print axioms lower_ray
#print axioms star_energy
#print axioms next_rank_budget
#print axioms star_grid
#print axioms clip_root
#print axioms rare_fixed_label
#print axioms second_rank_substitution
end PrimeCellGeometry
