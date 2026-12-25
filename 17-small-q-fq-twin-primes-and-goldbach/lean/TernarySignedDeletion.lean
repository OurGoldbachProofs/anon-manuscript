import Walk
import PathEnergy
import TopDigits
import PrimeMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

namespace TernarySignedDeletion
open Std Lean.Grind

theorem balanced (a r s h t : Nat) (hm : h ≤ r+s) (hl : t ≤ h) :
    t ≤ a+2*(r+s-a) := by
  omega

theorem balanced_window (r j h : Nat) (hr : 50*r ≤ 61*h)
    (hj : 10*j ≤ 3*h) (hh : 0 < h) : h + r + 2*j < 4*h := by
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem large_masks (x b c : R) (hx : 20*x+1000000*c ≤ 3) (hc : 0 < c)
    (hb : 3 ≤ 4*b) : 2+2*x-4*b ≤ -2*c ∧ 2*x-1 ≤ -2*c ∧ 4*x+3 ≤ 4 := by
  grind

def Coarse (x b z r L l k u : R) : Prop :=
  6*u ≤ 10*x-1-3*k ∨ 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l

theorem early_exit (x b z r L t l g p k c u : R)
    (data : Regular x b z r L t l g p k c)
    (exit : ((2*x ≤ k ∨ 2*x ≤ r) ∧ Coarse x b z r L l k u) ∨
      (5 ≤ 12*L ∧ 1 ≤ 8*(L-2*t) ∧ Coarse x b z r L l k u) ∨
      Coarse x b z r L l (2*x) u) :
    u ≤ -c := by
  unfold Regular Cap at data
  unfold Coarse at exit
  grind

/-- The coarse test is applied to the original graph, independently of
    the three-step argument on its translates. -/
def Original (x b z r L l p k S d e u : R) : Prop :=
  (12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l) ∨
  (∃ X Y, Edges x b p 0 l k S S d e X Y u ∧ 2*S ≤ -4*b-2*l+4*x-Y)

/-- This is the full exponent elimination, with the analytic estimates
    as hypotheses. The actual sums and asymptotic factors are external. -/
theorem lp (x b z r L t l g p a k S T d e X Y u c H D : R)
    (hx : 20*x+1000000*c ≤ 3) (hx0 : 1 ≤ 8*x) (hc : 0 < c)
    (hz : 0 ≤ z) (hr : z ≤ r) (hL : r+2*t ≤ L)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (ha : a=2*b-z) (mask : g+l+p ≤ b ∧ z ≤ 2*b ∧ z ≤ 2*(g+l+p))
    (cap : Cap L t k)
    (branch :
      (2*u ≤ 2*x-2*b+z-l-k ∧ 2*x+z+2*c ≤ 2*b+l+k) ∨
      (2*b+l+k ≤ 2*x+z+2*c ∧
        (((2*x ≤ k ∨ 2*x ≤ r) ∧ Coarse x b z r L l k u) ∨
         (5 ≤ 12*L ∧ 1 ≤ 8*(L-2*t) ∧ Coarse x b z r L l k u) ∨
         Coarse x b z r L l (2*x) u ∨
          (6*e ≤ 6*(-3+3*x+b+L-2*t-g)-r+z ∧ Original x b z r L l p k S d e u ∧
           Edges x b p a l k S T d e X Y u ∧ Walk x b a l r z p T d X Y H D)))) :
    u ≤ -c := by
  rcases branch with drop | ⟨keep,rest⟩
  · grind
  have data : Regular x b z r L t l g p k c :=
    ⟨hx0,hx,hc,hz,hr,hL,ht,hg,hp,hl,mask.1,mask.2.1,mask.2.2,keep,cap⟩
  have easy := early_exit x b z r L t l g p k c u data
  rcases rest with h | h | h | ⟨sz,orig,edges,path⟩
  · exact easy (.inl h)
  · exact easy (.inr (.inl h))
  · exact easy (.inr (.inr h))
  rcases orig with short | ⟨i,j,ed,long⟩
  · exact walk_bound x b z r L t l g p a k S T d e X Y u c H D data edges ha sz short path
  · exact first_long x b z r L t l g p 0 k S S d e i j u c data ed sz (by grind)

theorem exponent (x ξ c : R) (hx : x ≤ ξ) (endpt : 20*ξ < 3)
    (margin : 1000000*c = 3-20*ξ) (low : 1 ≤ 8*x) :
    0 < c ∧ 20*x+1000000*c ≤ 3 ∧ 8000*c < 1 ∧
      20*(2+2*x)+2000000*c ≤ 46 := by
  grind

/-- A closed-end witness for the relaxed inequalities, not an edge set. -/
theorem boundary : ∃ x b S T e d n N X m : Rat,
    20*x=3 ∧ b=x ∧ S+2*x+2*b=0 ∧ e= -3+3*x+b ∧ d=2*(b+S)+e ∧
    S=n+d ∧ T=N+d ∧ 2*b+2*n+d+e=0 ∧ N=n+2*b ∧
    2*X+m=N ∧ m=2*x+2*b ∧ 2*T= -4*b+4*x+4*b-X ∧
    2*S= -4*b+4*x-X := by
  exact ⟨3/20,3/20,-3/5,-3/10,-12/5,-33/10,27/10,3,6/5,3/5, by decide +kernel⟩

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
#print axioms TernarySignedDeletion.top_digits
#print axioms TernarySignedDeletion.mask_phase
#print axioms TernarySignedDeletion.stationary_pair
#print axioms TernarySignedDeletion.singular_pair
#print axioms TernarySignedDeletion.residue_test
#print axioms TernarySignedDeletion.projection_place
#print axioms TernarySignedDeletion.lost_divisor
#print axioms TernarySignedDeletion.common_place
#print axioms TernarySignedDeletion.geometry
#print axioms TernarySignedDeletion.screening
#print axioms TernarySignedDeletion.common_support
#print axioms TernarySignedDeletion.coarse_long
#print axioms TernarySignedDeletion.coarse_short
#print axioms TernarySignedDeletion.remainder
#print axioms TernarySignedDeletion.square_exception
#print axioms TernarySignedDeletion.simple_or_square
#print axioms TernarySignedDeletion.derivative_shift
#print axioms TernarySignedDeletion.derivative_gain
#print axioms TernarySignedDeletion.paired_refund
#print axioms TernarySignedDeletion.completion
#print axioms TernarySignedDeletion.projection_kernel
#print axioms TernarySignedDeletion.conditional_fourth
#print axioms TernarySignedDeletion.lifted_difference
#print axioms TernarySignedDeletion.projected_count
#print axioms TernarySignedDeletion.translate
#print axioms TernarySignedDeletion.edge_transfer
#print axioms TernarySignedDeletion.final_lifts
#print axioms TernarySignedDeletion.mixed_lengths
#print axioms TernarySignedDeletion.collision_cost
#print axioms TernarySignedDeletion.stop_or_continue
#print axioms TernarySignedDeletion.first_long
#print axioms TernarySignedDeletion.ranges
#print axioms TernarySignedDeletion.both_short
#print axioms TernarySignedDeletion.unique_lift
#print axioms TernarySignedDeletion.multiple_lifts
#print axioms TernarySignedDeletion.walk_bound
#print axioms TernarySignedDeletion.high_indices
#print axioms TernarySignedDeletion.high_length
#print axioms TernarySignedDeletion.prefix_count
#print axioms TernarySignedDeletion.split_phase
#print axioms TernarySignedDeletion.high_linear
#print axioms TernarySignedDeletion.gradient_change
#print axioms TernarySignedDeletion.first_difference
#print axioms TernarySignedDeletion.triangular_pair
#print axioms TernarySignedDeletion.top_mixed
#print axioms TernarySignedDeletion.top_range
#print axioms TernarySignedDeletion.pure_top
#print axioms PrimeMoments.pair_sum
#print axioms PrimeMoments.diagonal_identity
#print axioms PrimeMoments.phase_pair_count
#print axioms PrimeMoments.change_identity
#print axioms PrimeMoments.redistribution
#print axioms PrimeMoments.row_sum
#print axioms PrimeMoments.bilinear_sum
#print axioms PrimeMoments.square_sum
#print axioms PrimeMoments.square_nonnegative
#print axioms PrimeMoments.positive_kernel
#print axioms PrimeMoments.shift_kernel
#print axioms PrimeMoments.shift_all
#print axioms PrimeMoments.fourth_cap
#print axioms PrimeMoments.window
#print axioms PrimeMoments.stability
#print axioms PrimeMoments.necessary_cost
#print axioms PrimeMoments.interpolation
#print axioms TernarySignedDeletion.balanced
#print axioms TernarySignedDeletion.balanced_window
#print axioms TernarySignedDeletion.large_masks
#print axioms TernarySignedDeletion.early_exit
#print axioms TernarySignedDeletion.lp
#print axioms TernarySignedDeletion.exponent
#print axioms TernarySignedDeletion.boundary
#print axioms TernarySignedDeletion.eliminate_midpoint
#print axioms TernarySignedDeletion.exceptional_fiber
#print axioms TernarySignedDeletion.quotient_remainder
#print axioms SpectralWindow.linear
#print axioms SpectralWindow.flip
#print axioms SpectralWindow.through
#print axioms SpectralWindow.interchange
#print axioms SpectralWindow.right
#print axioms SpectralWindow.left
#print axioms SpectralWindow.polarization
#print axioms SpectralWindow.rearrange
#print axioms SpectralWindow.identity
#print axioms SpectralWindow.mono
#print axioms SpectralWindow.norm_nonneg
#print axioms SpectralWindow.phase_le_one
#print axioms SpectralWindow.fejer
#print axioms PathEnergy.scalar
#print axioms PathEnergy.flat
#print axioms PathEnergy.square_product
#print axioms PathEnergy.expansion
#print axioms PathEnergy.nonneg
#print axioms PathEnergy.collision
#print axioms PathEnergy.path_sum
#print axioms PathEnergy.stop
