import TraceBounds
import ProjectedCorner

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace TernarySignedDeletion
open Std Lean.Grind

theorem balanced (a r s h t : Nat) (hm : h ≤ r+s) (hl : t ≤ h) :
    t ≤ a+2*(r+s-a) := by
  omega

theorem balanced_window (r j h : Nat) (hr : 50*r ≤ 61*h) (hj : 7*j ≤ 2*h) :
    h + r + 2*j ≤ 4*h := by
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem large_masks (x b c : R) (hx : 7*x+100*c ≤ 1) (hc : 0 < c)
    (hb : 3 ≤ 4*b) : 2+2*x-4*b ≤ -2*c ∧ 2*x-1 ≤ -2*c ∧ 4*x+3 ≤ 4 := by
  grind

theorem zero_product (x l c : R) (hx : 7*x+100*c ≤ 1) (hc : 0 < c)
    (hl : l ≤ 2*x+2*c) : 2*x+l-1 ≤ -2*c := by
  grind

/-- The coarse alternative represents either a long walk or a short one.
    In the exceptional geometric part the energy parameter is 2*x. -/
def Coarse (x b z r L k u : R) : Prop :=
  6*u ≤ 10*x-1-3*k ∨ 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L

/-- The two orientations operate on the very same regularized translated block. -/
def Trace (x b a S' d X : R) : Prop :=
  3*S' ≤ -4*b+2*(1+x+a)+d ∨ 3*S' ≤ -4*b+4*x+2*a+S'-X

theorem lp (x b z r L t l g p a k S S' d e u m X Y c : R)
    (hx : 7*x+100*c ≤ 1) (hc : 0 < c) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hr : z ≤ r) (hL : r+2*t ≤ L)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (ha : a=2*b-z) (mask : z ≤ 2*b ∧ z ≤ 2*(g+l+p))
    (cap : (L ≤ 2*x ∧ k=L-t) ∨ (2*x ≤ L ∧ 2*k=L-2*t+2*x))
    (branch :
      (2*u ≤ 2*x-2*b+z-l-k ∧ 2*x+z+2*c ≤ 2*b+l+k) ∨
      (2*b+l+k ≤ 2*x+z+2*c ∧
        ((2*x ≤ L ∧ Coarse x b z r L k u) ∨
        (L ≤ 2*x ∧ Coarse x b z r L (2*x) u) ∨
        (L ≤ 2*x ∧ S+a ≤ S' ∧ d=2*(b-p+S-u)+e ∧
         2*u ≤ 2*(b-p)+S+2*x-l-k ∧ e ≤ -3+3*x+b+L-2*t-g ∧
         Trace x b a S' d X ∧ Trace x b a S' d Y ∧
         m ≤ 2*x+2*l+a ∧ 2*u ≤ 2*b-2*p+S+e+X+Y+m-a)))) :
    u ≤ -c := by
  rcases branch with drop | ⟨keep,rest⟩
  · grind
  rcases rest with ⟨h,w⟩ | ⟨h,w⟩ | ⟨h,lf,wt,en,sz,wr,wc,cm,ed⟩
  · exact early_exit x b z r L t k u c hx hc hb hz (by grind) hL (by grind) w
  · exact early_exit x b z r L t (2*x) u c hx hc hb hz (by grind) hL (by grind) w
  · have he : k = L-t := by grind
    rw [he] at en keep
    exact signed_block x b p z g a t L l S S' d e u m X Y c hx hc ha ht hp hg hl
      (by grind) (by grind) (by grind) (by grind) lf wt (by grind) sz wr wc cm ed

/-- A witness at the closed boundary of the short-walk inequalities. -/
theorem boundary : ∃ x S e d N X m : Rat,
    7*x=1 ∧ S+2*x=0 ∧ e= -3+3*x ∧ d=2*S+e ∧ S=N+d ∧
    2*N+d+e=0 ∧ 3*S=2*(1+x)+d ∧ 2*X+m=N ∧ m=2*x ∧
    0 ≤ 15*x-1 := by
  exact ⟨1/7, -2/7, -18/7, -22/7, 20/7, 9/7, 2/7, by decide +kernel⟩

end TernarySignedDeletion
#print axioms TernarySignedDeletion.overlap
#print axioms TernarySignedDeletion.common_mask
#print axioms TernarySignedDeletion.common_difference
#print axioms TernarySignedDeletion.union_depth
#print axioms TernarySignedDeletion.half_cost
#print axioms TernarySignedDeletion.square_row
#print axioms TernarySignedDeletion.odd_terminal
#print axioms TernarySignedDeletion.active_shift
#print axioms TernarySignedDeletion.high_shift
#print axioms TernarySignedDeletion.two_sides
#print axioms TernarySignedDeletion.depth_refund
#print axioms TernarySignedDeletion.dual_orientation
#print axioms TernarySignedDeletion.mask_cost
#print axioms TernarySignedDeletion.mask_phase
#print axioms TernarySignedDeletion.stationary_pair
#print axioms TernarySignedDeletion.singular_pair
#print axioms TernarySignedDeletion.residue_test
#print axioms ProjectedCorner.one_row
#print axioms ProjectedCorner.all_rows
#print axioms ProjectedCorner.record_variance
#print axioms ProjectedCorner.two_tables
#print axioms ProjectedCorner.sign_corner
#print axioms ProjectedCorner.projected
#print axioms ProjectedCorner.sign_saving
#print axioms ProjectedCorner.pair_corner
#print axioms ProjectedCorner.near_denominator
#print axioms ProjectedCorner.energy_window
#print axioms ProjectedCorner.fourth_moment
#print axioms TernarySignedDeletion.balanced
#print axioms TernarySignedDeletion.balanced_window
#print axioms TernarySignedDeletion.large_masks
#print axioms TernarySignedDeletion.zero_product
#print axioms TernarySignedDeletion.lp
#print axioms TernarySignedDeletion.boundary
#print axioms TernarySignedDeletion.geometry
#print axioms TernarySignedDeletion.screening
#print axioms TernarySignedDeletion.common_support
#print axioms TernarySignedDeletion.coarse_long
#print axioms TernarySignedDeletion.coarse_short
#print axioms TernarySignedDeletion.early_exit
#print axioms TernarySignedDeletion.completion
#print axioms TernarySignedDeletion.lifted_difference
#print axioms TernarySignedDeletion.projected_count
#print axioms TernarySignedDeletion.edge_transfer
#print axioms TernarySignedDeletion.short_budget
#print axioms TernarySignedDeletion.long_budget
#print axioms TernarySignedDeletion.signed_block
#print axioms TernarySignedDeletion.translate
#print axioms TernarySignedDeletion.special_layers
#print axioms TernarySignedDeletion.top_digits
#print axioms TernarySignedDeletion.top_layers
#print axioms ProjectedCorner.spectral_interpolation
