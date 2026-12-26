import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Char5.QuinticWindow

/-- All coordinates have a common denominator n. -/
def inside (n u v : Int) : Prop :=
  0 < n ∧ 8*u ≥ 3*n ∧ 5*v - 3*u ≥ n ∧ 5*v + 2*u ≤ 3*n ∧ 14*u + 8*v ≤ 9*n

def left (n u v : Int) : Prop :=
  0 < n ∧ 3*u ≥ n ∧ v ≤ 4*u-n ∧ 5*v+2*u ≤ 3*n ∧
  13*v-7*u ≥ 3*n ∧ (14*u+8*v ≤ 9*n ∨ u+6*v ≤ 3*n)

theorem gap (n u v : Int) :
    10*(v-u) < 3*(n-u-v) ↔ 13*v-7*u < 3*n := by omega

theorem high_corner (n u v : Int) (hu : 8*u ≥ 3*n)
    (hv : 5*v-3*u ≥ n) (hr : 14*u+8*v > 9*n) : u+6*v > 3*n := by
  omega

theorem row_margins (m delta e : Int)
    (h : 3*m - 10*delta ≥ 40*e) (hl : 4*delta ≥ m) (he : 1 ≤ e)
    (a l : Int) (ha : 4*a ≤ m-4*e) (ha' : m-4*e < 4*(a+1))
    (hq : 20*l ≤ m-20*e) (hq' : m-20*e < 20*(l+1)) :
    l ≥ e ∧ m-(e+4*a) ≥ 3*e ∧ a+l-delta ≥ e ∧
    a-5*l ≥ 4*e ∧ delta-5*l ≥ 5*e ∧
    4*(a-5*l)-3 ≥ e ∧ m+a-e-5*l ≥ m+3*e := by omega

theorem selection_limit (m delta s a l : Int)
    (hs : 0 ≤ s) (hc : s + 4*a < m) (hd : 5*l ≤ a) (hm : delta < a+l) :
    10*delta < 3*m := by omega

theorem old_direction_limit (m delta s a : Int)
    (hs : 0 ≤ s) (hc : s+4*a < m) (hm : delta < a) : 4*delta < m := by omega

theorem surviving_coordinates (n u v : Int) (hp : left n u v) :
    45*u ≥ 16*n ∧ 238*u ≤ 93*n ∧ 45*v ≥ 19*n ∧ 11*v ≤ 5*n ∧
    14*u+8*v ≤ 9*n ∧ u < v ∧ 2*v < n := by
  unfold left at hp
  omega

theorem square_margins (n u v : Int) (hp : left n u v) :
    v-u < 2*(n-2*v) ∧ 13*(n-2*v) ≤ 7*(n-2*u) ∧
    52*(n-2*v) > 7*(n-v) ∧ 26*(n-2*v) ≤ 7*(n-v) ∧
    4*(n-2*u) < n+u ∧ n-2*u < v ∧ n-2*v < u := by
  unfold left at hp
  omega

theorem split_union (n v y d : Int)
    (hd : 7*d < 13*(n-2*v)) :
    (10*(v-y) < 3*(n-y-v)) ∨ d+2*y < n := by omega

theorem even_pair (n v d count : Int)
    (hd : 0 < d) (h : 4*d > n-v) (he : count % 2 = 0)
    (hk : 0 < count) (hf : count*d ≤ n-v) : count = 2 := by
  apply Classical.byContradiction
  intro hne
  have hc : 4 ≤ count := by omega
  have hmul := Int.mul_le_mul_of_nonneg_right hc (Int.le_of_lt hd)
  omega

theorem old_witness (u v : Int) (hu : 76 ≤ u ∧ u ≤ 77)
    (hv : 88 ≤ v ∧ v ≤ 89) : inside 200 u v ∧ 13*v-7*u > 600 := by
  unfold inside
  omega

theorem discrete_split (a b : Int) (hab : a + b = 111) (hle : a ≤ b)
    (hmin : 46 ≤ a) : 200-77-89 < a ∧ 3*a < 77+89 := by omega

end ExactOddAsymptotic.Char5.QuinticWindow
