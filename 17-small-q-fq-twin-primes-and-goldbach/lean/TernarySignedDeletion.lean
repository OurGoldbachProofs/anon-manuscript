import QuarticDepth
import CartierWindow
import EulerWindow
import Walk
import PathEnergy
import StationarySystem
import ConvolutionTest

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
    (hj : 58*j ≤ 18*h) (hh : 0 < h) : h + r + 2*j < 4*h := by
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem large_masks (x b c : R) (hx : 58*x+100000000*c ≤ 9) (hc : 0 < c)
    (hb : 3 ≤ 4*b) : 2+2*x-4*b ≤ -2*c ∧ 2*x-1 ≤ -2*c ∧ 4*x+3 ≤ 4 := by
  grind

def Coarse (x b z r L l k u : R) : Prop :=
  6*u ≤ 10*x-1-3*k ∨ 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l

theorem early_exit (x b z r L t l g p k c u : R)
    (data : Regular x b z r L t l g p k c)
    (exit : ((2*x ≤ k) ∧ Coarse x b z r L l k u) ∨
      (4 ≤ 5*L ∧ 4 ≤ 15*(L-2*t) ∧ Coarse x b z r L l k u) ∨
      Coarse x b z r L l (2*x) u) :
    u ≤ -c := by
  unfold Regular Cap at data
  unfold Coarse at exit
  grind

/-- The coarse test is applied to the original graph, independently of
    the three-step argument on its translates. -/
def Original (x b z r L l p k S d e u : R) : Prop :=
  (12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l) ∨
  (∃ X Y, Edges r x b p 0 l k S S d e X Y u ∧ 2*S ≤ -4*b-2*l+4*x-Y)

/-- This is the full exponent elimination, with the analytic estimates
    as hypotheses. The actual sums and asymptotic factors are external. -/
theorem lp (x b z r L t l g p a k S T d e X Y u c H D : R)
    (hx : 58*x+100000000*c ≤ 9) (hx0 : 1 ≤ 7*x) (hc : 0 < c)
    (hz : 0 ≤ z) (hr : z ≤ r) (hL : r+2*t ≤ L)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (ha : a=2*b-z) (mask : g+l+p ≤ b ∧ z ≤ 2*b ∧ z ≤ 2*(g+l+p))
    (cap : Cap x L t k)
    (branch :
      (2*u ≤ 2*x-2*b+z-l-k ∧ 2*x+z+2*c ≤ 2*b+l+k) ∨
      (2*b+l+k ≤ 2*x+z+2*c ∧
        (((2*x ≤ k) ∧ Coarse x b z r L l k u) ∨
         (4 ≤ 5*L ∧ 4 ≤ 15*(L-2*t) ∧ Coarse x b z r L l k u) ∨
         Coarse x b z r L l (2*x) u ∨
          ((5*e ≤ 5*(-3+3*x+b+L-2*t-g)-2*r+2*z ∧ 3*e ≤ 3*(-3+3*x+b+L-g)-L) ∧ Joint x b p l g S u ∧ Original x b z r L l p k S d e u ∧
           Edges r x b p a l k S T d e X Y u ∧ Walk x b a l r z p T d X Y H D)))) :
    u ≤ -c := by
  rcases branch with drop | ⟨keep,rest⟩
  · grind
  have data : Regular x b z r L t l g p k c :=
    ⟨hx0,hx,hc,hz,hr,hL,ht,hg,hp,hl,mask.1,mask.2.1,mask.2.2,keep,cap⟩
  have easy := early_exit x b z r L t l g p k c u data
  rcases rest with h | h | h | ⟨sz,joint,orig,edges,path⟩
  · exact easy (.inl h)
  · exact easy (.inr (.inl h))
  · exact easy (.inr (.inr h))
  rcases orig with short | ⟨i,j,ed,long⟩
  · exact walk_bound x b z r L t l g p a k S T d e X Y u c H D data edges ha sz short joint path
  · exact first_long x b z r L t l g p 0 k S S d e i j u c data ed sz joint (by grind)

theorem exponent (x ξ c : R) (hx : x ≤ ξ) (endpt : 58*ξ < 9)
    (margin : 100000000*c = 9-58*ξ) (low : 1 ≤ 7*x) :
    0 < c ∧ 58*x+100000000*c ≤ 9 ∧ 7000000*c < 1 ∧
      58*(2+2*x)+200000000*c ≤ 134 := by
  grind

/-- The former equality configuration violates the joint mask estimate. -/
theorem removed (x b S : R) (hx : 20*x=3) (hb : b=x) (hS : 5*S= -3) :
    ¬ Joint x b 0 0 0 S 0 := by
  unfold Joint
  grind

theorem removed_short (x L e : R) (hx : 33*x=5) (hL : 11*L=2) (he : 11*e= -26) :
    ¬ 3*e ≤ 3*(-3+3*x+L)-L := by
  grind

/-- The two graphs put the same obstruction at the new endpoint. -/
theorem boundary : ∃ x b S e d X T : Rat,
    58*x=9 ∧ b=x ∧ S+2*b+2*x=(1-5*x-b)/2 ∧
    e= -3+3*x+b ∧ d=2*(b+S)+e ∧ T=S+2*b ∧
    S-d=2*X+2*x ∧ T-d=2*X+2*x+2*b ∧
    2*S= -4*b+4*x-X ∧ 2*T= -4*b+4*x+4*b-X ∧
    2+2*x=67/29 := by
  exact ⟨9/58,9/58,-17/29,-69/29,-94/29,34/29,-8/29,by decide +kernel⟩

end TernarySignedDeletion

#print axioms PrimeMoments.vaughan
#print axioms PrimeMoments.squared_vaughan
#print axioms PrimeMoments.short_cut
#print axioms PrimeMoments.two_long_slots
#print axioms PrimeMoments.wrap_budget
#print axioms PrimeMoments.alias_exponent
#print axioms PrimeMoments.alias_factor
#print axioms PrimeMoments.multiplicity_tail
#print axioms PrimeMoments.cutoff_empty
#print axioms EulerWindow.triangular
#print axioms EulerWindow.signed_wrap
#print axioms EulerWindow.weighted_alias
#print axioms EulerWindow.crossing
#print axioms EulerWindow.moves
#print axioms EulerWindow.large_slots
#print axioms EulerWindow.prime_supply
#print axioms EulerWindow.new_degree
#print axioms EulerWindow.two_vectors
#print axioms EulerWindow.retained
#print axioms TernarySignedDeletion.parametrization
#print axioms TernarySignedDeletion.second_sheet
#print axioms TernarySignedDeletion.opposite_poles
#print axioms TernarySignedDeletion.joint_kernel
#print axioms TernarySignedDeletion.zero_extension
#print axioms TernarySignedDeletion.active_extension
#print axioms TernarySignedDeletion.exceptional_twists
#print axioms TernarySignedDeletion.assemble_joint
#print axioms TernarySignedDeletion.joint_fourth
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
#print axioms TernarySignedDeletion.eliminate_midpoint
#print axioms TernarySignedDeletion.exceptional_fiber
#print axioms TernarySignedDeletion.quotient_remainder
#print axioms PathEnergy.scalar
#print axioms PathEnergy.flat
#print axioms PathEnergy.square_product
#print axioms PathEnergy.expansion
#print axioms PathEnergy.nonneg
#print axioms PathEnergy.collision
#print axioms PathEnergy.path_sum
#print axioms PathEnergy.stop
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
#print axioms QuadraticWindow.endpoints
#print axioms QuadraticWindow.truncation
#print axioms QuadraticWindow.radical
#print axioms QuadraticWindow.same_stage
#print axioms QuadraticWindow.drop_stage
#print axioms QuadraticWindow.smith_telescope
#print axioms QuadraticWindow.high_count
#print axioms QuadraticWindow.rank_bound
#print axioms QuadraticWindow.long_window
#print axioms QuadraticWindow.short_window
#print axioms QuadraticWindow.all_depths
#print axioms QuadraticWindow.mixed
#print axioms QuadraticWindow.pure
#print axioms QuadraticWindow.union_bound
#print axioms TernarySignedDeletion.cleared
#print axioms TernarySignedDeletion.invariant_coefficient
#print axioms TernarySignedDeletion.pair_coefficient
#print axioms TernarySignedDeletion.bilinear_translate
#print axioms TernarySignedDeletion.shift_window
#print axioms TernarySignedDeletion.forced_class
#print axioms TernarySignedDeletion.sixth_shift
#print axioms TernarySignedDeletion.fifth_shift
#print axioms TernarySignedDeletion.capped_distance
#print axioms TernarySignedDeletion.two_nearest
#print axioms TernarySignedDeletion.total_budget
#print axioms TernarySignedDeletion.shared_budget
#print axioms TernarySignedDeletion.two_bounds
#print axioms TernarySignedDeletion.length_profile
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
#print axioms TernarySignedDeletion.normalized_phase
#print axioms TernarySignedDeletion.tangent_phase
#print axioms TernarySignedDeletion.sheet
#print axioms TernarySignedDeletion.cubic_part
#print axioms TernarySignedDeletion.determinant_factor
#print axioms TernarySignedDeletion.nonzero_slope
#print axioms TernarySignedDeletion.square_fiber
#print axioms TernarySignedDeletion.fiber_cost
#print axioms TernarySignedDeletion.normal_indices
#print axioms TernarySignedDeletion.free_prefix
#print axioms TernarySignedDeletion.lost_rows
#print axioms TernarySignedDeletion.joint_cost
#print axioms TernarySignedDeletion.long_prefix
#print axioms TernarySignedDeletion.stationary_count
#print axioms TernarySignedDeletion.high_mixed
#print axioms TernarySignedDeletion.high_pure
#print axioms TernarySignedDeletion.top_union
#print axioms TangentPencil.lines
#print axioms TangentPencil.planes_first
#print axioms TangentPencil.planes_rest
#print axioms TangentPencil.hyperplanes
#print axioms TangentPencil.ambient
#print axioms TangentPencil.isotropic_plane
#print axioms TernarySignedDeletion.balanced
#print axioms TernarySignedDeletion.balanced_window
#print axioms TernarySignedDeletion.large_masks
#print axioms TernarySignedDeletion.early_exit
#print axioms TernarySignedDeletion.lp
#print axioms TernarySignedDeletion.exponent
#print axioms TernarySignedDeletion.removed
#print axioms TernarySignedDeletion.removed_short
#print axioms TernarySignedDeletion.boundary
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
#print axioms TernarySignedDeletion.paired_refund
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
#print axioms CartierWindow.fibre00
#print axioms CartierWindow.fibre01
#print axioms CartierWindow.fibre02
#print axioms CartierWindow.fibre10
#print axioms CartierWindow.fibre11
#print axioms CartierWindow.fibre12
#print axioms CartierWindow.fibre20
#print axioms CartierWindow.fibre21
#print axioms CartierWindow.fibre22
#print axioms CartierWindow.residue_sum
#print axioms CartierWindow.survivor
#print axioms CartierWindow.capped_length
#print axioms CartierWindow.small_step
#print axioms CartierWindow.log_volume
#print axioms CartierWindow.deep
#print axioms CartierWindow.geometric
#print axioms CartierWindow.shallow
#print axioms CartierWindow.mixed
#print axioms CartierWindow.pure
