import ModularTorus.Cosets
import ModularTorus.Cover
import ModularTorus.Fourier
import ModularTorus.Product
import ModularTorus.Remainder
import TensorRigidity.ChartBound
import TensorRigidity.Filtration
import TensorRigidity.MinorCard
import TensorRigidity.MinorCore
import TensorRigidity.MinorCubic
import TensorRigidity.MinorDescent
import TensorRigidity.MinorExchange
import TensorRigidity.MinorFull
import TensorRigidity.MinorPhi
import TensorRigidity.MinorPigeonhole
import TensorRigidity.MinorSplit
import TensorRigidity.Pencil
import TensorRigidity.PencilBinary
import TensorRigidity.PencilBridge
import TensorRigidity.PencilList
import TensorRigidity.PencilListProject
import TensorRigidity.PencilListSplit
import TensorRigidity.PencilPoles
import TensorRigidity.PencilRank
import TensorRigidity.PencilSharp
import TensorRigidity.PencilSlots
import TensorRigidity.PencilStar
import TensorRigidity.PencilWitness
import TensorRigidity.PointCount
import TensorRigidity.Rational
import TensorRigidity.SeparateExample
import TensorRigidity.SeparateFactor
import TensorRigidity.SeparateFactorBasis
import TensorRigidity.SeparateFactorFlatten
import TensorRigidity.SeparateLine
import TensorRigidity.SeparatePair
import TensorRigidity.SeparatePivot
import TensorRigidity.SeparateProjection
import TensorRigidity.SeparateThree
import TensorRigidity.SharpChart
import TensorRigidity.SharpCount
import TensorRigidity.SharpDiff
import TensorRigidity.SharpExtract
import TensorRigidity.SharpField
import TensorRigidity.SharpKernel
import TensorRigidity.SharpSupport
import TensorRigidity.SharpSystem
import TensorRigidity.SharpTheorem
import TensorRigidity.Stratum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

#print axioms ModularTorus.kernelIndex
#print axioms ModularTorus.indexPos
#print axioms ModularTorus.hitsIdentity
#print axioms ModularTorus.cosetCap
#print axioms ModularTorus.assembleSpectrum
#print axioms ModularTorus.liftInj
#print axioms ModularTorus.liftWave
#print axioms ModularTorus.bandPeak
#print axioms ModularTorus.bandEnergy
#print axioms ModularTorus.fullMoment
#print axioms ModularTorus.coverSum
#print axioms ModularTorus.covering
#print axioms ModularTorus.maxBound
#print axioms ModularTorus.total
#print axioms ModularTorus.regroup
#print axioms ModularTorus.orthog
#print axioms ModularTorus.parseval
#print axioms ModularTorus.collision
#print axioms ModularTorus.exactDeficit
#print axioms ModularTorus.capacity
#print axioms ModularTorus.saturated
#print axioms ModularTorus.peak
#print axioms ModularTorus.zeroWave
#print axioms ModularTorus.energy
#print axioms ModularTorus.wave_product
#print axioms ModularTorus.fourth_moment
#print axioms ModularTorus.mul_energy_bound
#print axioms ModularTorus.empty_load
#print axioms ModularTorus.count_image
#print axioms ModularTorus.cauchy_product
#print axioms ModularTorus.cauchy_ratio
#print axioms ModularTorus.mem_saturation
#print axioms ModularTorus.saturation_card
#print axioms ModularTorus.saturation_bound
#print axioms ModularTorus.merge
#print axioms ModularTorus.load_loss
#print axioms ModularTorus.remainder_energy
#print axioms ModularTorus.corrected_band
#print axioms ModularTorus.fractional_cover
#print axioms TensorRigidity.Chart.uniform_power
#print axioms TensorRigidity.Chart.uniform_nil
#print axioms TensorRigidity.Chart.stage_twist
#print axioms TensorRigidity.Chart.stage_eq
#print axioms TensorRigidity.Chart.chart_count
#print axioms TensorRigidity.Chart.reduceAt_zero
#print axioms TensorRigidity.Chart.param_zero
#print axioms TensorRigidity.Chart.product_drop
#print axioms TensorRigidity.Chart.drop
#print axioms TensorRigidity.Chart.quadratic_drop
#print axioms TensorRigidity.Minor.one_stage
#print axioms TensorRigidity.Minor.coord_stage
#print axioms TensorRigidity.Minor.stage_linear
#print axioms TensorRigidity.Minor.stage_stable_product
#print axioms TensorRigidity.Minor.stage_full
#print axioms TensorRigidity.Minor.stage_monomials
#print axioms TensorRigidity.Minor.card_of_stage
#print axioms TensorRigidity.Minor.form_support
#print axioms TensorRigidity.Minor.substitute_quad
#print axioms TensorRigidity.Minor.core_quad_sum
#print axioms TensorRigidity.Minor.core_power
#print axioms TensorRigidity.Minor.place_perm_three
#print axioms TensorRigidity.Minor.cubic_monomial
#print axioms TensorRigidity.Minor.cubic_term
#print axioms TensorRigidity.Minor.cubic_quad
#print axioms TensorRigidity.Minor.cubic_span
#print axioms TensorRigidity.Minor.cubic_product
#print axioms TensorRigidity.Minor.binary_cube
#print axioms TensorRigidity.Minor.pair_sum_left
#print axioms TensorRigidity.Minor.pair_sum_right
#print axioms TensorRigidity.Minor.pair_v
#print axioms TensorRigidity.Minor.pair_map
#print axioms TensorRigidity.Minor.fixed_columns
#print axioms TensorRigidity.Minor.raise_minors
#print axioms TensorRigidity.Minor.iterate_minors
#print axioms TensorRigidity.Minor.expand
#print axioms TensorRigidity.Minor.vanish
#print axioms TensorRigidity.Minor.border_sum
#print axioms TensorRigidity.Minor.border_eval
#print axioms TensorRigidity.Minor.exchange_zero
#print axioms TensorRigidity.Minor.swap_of_exchange
#print axioms TensorRigidity.Minor.mem_minors
#print axioms TensorRigidity.Minor.map_v
#print axioms TensorRigidity.Minor.exchange_mod
#print axioms TensorRigidity.Minor.swap_mod
#print axioms TensorRigidity.Minor.kernel_transfer
#print axioms TensorRigidity.Minor.pair_dot
#print axioms TensorRigidity.Minor.full_annihilates
#print axioms TensorRigidity.Minor.full_row
#print axioms TensorRigidity.Minor.order_one
#print axioms TensorRigidity.Minor.full_times_one
#print axioms TensorRigidity.Minor.nilpotence
#print axioms TensorRigidity.Minor.place_perm
#print axioms TensorRigidity.Minor.phi_monomial
#print axioms TensorRigidity.Minor.phi_term
#print axioms TensorRigidity.Minor.phi_quad
#print axioms TensorRigidity.Minor.phi_span
#print axioms TensorRigidity.Minor.place_replicate
#print axioms TensorRigidity.Minor.marked_product
#print axioms TensorRigidity.Minor.columns_inj
#print axioms TensorRigidity.Minor.color_mem
#print axioms TensorRigidity.Minor.order_bijection
#print axioms TensorRigidity.Minor.reorder
#print axioms TensorRigidity.Minor.product_pigeonhole
#print axioms TensorRigidity.Minor.powers_of_minors
#print axioms TensorRigidity.Minor.alternating_triple
#print axioms TensorRigidity.Minor.alternating_product
#print axioms TensorRigidity.Minor.two_ideals
#print axioms TensorRigidity.Minor.split_step
#print axioms TensorRigidity.Pencil.move_map
#print axioms TensorRigidity.Pencil.eval_diagonal
#print axioms TensorRigidity.Pencil.max_rank
#print axioms TensorRigidity.Pencil.finite_field_max
#print axioms TensorRigidity.Pencil.moment_root
#print axioms TensorRigidity.Pencil.quad_two
#print axioms TensorRigidity.Pencil.moments
#print axioms TensorRigidity.Pencil.binary_cubic
#print axioms TensorRigidity.Pencil.peel_rank
#print axioms TensorRigidity.Pencil.peel_form
#print axioms TensorRigidity.Pencil.peel_column
#print axioms TensorRigidity.Pencil.peel_second
#print axioms TensorRigidity.Pencil.position_move
#print axioms TensorRigidity.Pencil.peel_support
#print axioms TensorRigidity.Pencil.error_rank
#print axioms TensorRigidity.Pencil.list_with_witness
#print axioms TensorRigidity.Pencil.arbitrary_center
#print axioms TensorRigidity.Pencil.slots_letter
#print axioms TensorRigidity.Pencil.slots_transitive
#print axioms TensorRigidity.Pencil.slots_rank
#print axioms TensorRigidity.Pencil.substitute_form
#print axioms TensorRigidity.Pencil.slots_form
#print axioms TensorRigidity.Pencil.twist_surj
#print axioms TensorRigidity.Pencil.quotient_error
#print axioms TensorRigidity.Pencil.split_count
#print axioms TensorRigidity.Pencil.pole_independence
#print axioms TensorRigidity.Pencil.row_rank
#print axioms TensorRigidity.Pencil.row_line
#print axioms TensorRigidity.Pencil.pole_basis
#print axioms TensorRigidity.Pencil.full_rows
#print axioms TensorRigidity.Pencil.rank_minor
#print axioms TensorRigidity.Pencil.specialize_rank
#print axioms TensorRigidity.Pencil.extend_rank
#print axioms TensorRigidity.Pencil.specialization
#print axioms TensorRigidity.Pencil.update_ranks
#print axioms TensorRigidity.Pencil.base_nonzero
#print axioms TensorRigidity.Pencil.base_max
#print axioms TensorRigidity.Pencil.extended_star
#print axioms TensorRigidity.Pencil.generic_star
#print axioms TensorRigidity.Pencil.cross_product
#print axioms TensorRigidity.Pencil.double_contraction
#print axioms TensorRigidity.Pencil.mixed_vanish
#print axioms TensorRigidity.Pencil.pure_tail_zero
#print axioms TensorRigidity.Pencil.one_pole_pure
#print axioms TensorRigidity.Pencil.attain_rank
#print axioms TensorRigidity.Pencil.symmetric
#print axioms TensorRigidity.Pencil.star_move
#print axioms TensorRigidity.Pencil.edge_value
#print axioms TensorRigidity.Pencil.star_value
#print axioms TensorRigidity.Pencil.star_diagonal
#print axioms TensorRigidity.Pencil.star_linear
#print axioms TensorRigidity.Pencil.star_map
#print axioms TensorRigidity.Pencil.pivot_entries
#print axioms TensorRigidity.Pencil.star_rank
#print axioms TensorRigidity.Pencil.star_full
#print axioms TensorRigidity.Pencil.star_one_missing
#print axioms TensorRigidity.Chart.affine_coordinates
#print axioms TensorRigidity.Chart.count_all
#print axioms TensorRigidity.Chart.affine_bound
#print axioms TensorRigidity.Chart.all_centers
#print axioms TensorRigidity.Chart.polynomial
#print axioms TensorRigidity.Chart.degree_one
#print axioms TensorRigidity.Chart.degree_two
#print axioms TensorRigidity.Sharp.power_product
#print axioms TensorRigidity.Sharp.scale_stage
#print axioms TensorRigidity.Sharp.scaled_full
#print axioms TensorRigidity.Sharp.card_full
#print axioms TensorRigidity.Sharp.det_stage
#print axioms TensorRigidity.Sharp.cramer_stage
#print axioms TensorRigidity.Sharp.cramer_count
#print axioms TensorRigidity.Separate.matrixUnit_apply
#print axioms TensorRigidity.Separate.identity_apply
#print axioms TensorRigidity.Separate.four_independent
#print axioms TensorRigidity.Separate.four_full
#print axioms TensorRigidity.Separate.four_no_left
#print axioms TensorRigidity.Separate.four_no_right
#print axioms TensorRigidity.Separate.factor_by_range
#print axioms TensorRigidity.Separate.right_concise
#print axioms TensorRigidity.Separate.factor_tensor
#print axioms TensorRigidity.Separate.basis_at
#print axioms TensorRigidity.Separate.extract_columns
#print axioms TensorRigidity.Separate.fix_range
#print axioms TensorRigidity.Separate.factor_columns
#print axioms TensorRigidity.Separate.pair_entry
#print axioms TensorRigidity.Separate.fix_two
#print axioms TensorRigidity.Separate.two_slot_rank_le
#print axioms TensorRigidity.Separate.factor_two
#print axioms TensorRigidity.Separate.reconstruct
#print axioms TensorRigidity.Separate.common_image
#print axioms TensorRigidity.Separate.dependent_pivot
#print axioms TensorRigidity.Separate.three_iff
#print axioms TensorRigidity.Separate.pair_from_three
#print axioms TensorRigidity.Separate.dual_pair
#print axioms TensorRigidity.Separate.kill_two
#print axioms TensorRigidity.Separate.kill_three
#print axioms TensorRigidity.Separate.zero_factor
#print axioms TensorRigidity.Separate.two_minor
#print axioms TensorRigidity.Separate.pair_line
#print axioms TensorRigidity.Separate.separate_two
#print axioms TensorRigidity.Separate.reverse_line
#print axioms TensorRigidity.Separate.minor_zero
#print axioms TensorRigidity.Separate.quadratic_zero
#print axioms TensorRigidity.Separate.zero_third
#print axioms TensorRigidity.Separate.shear_iff
#print axioms TensorRigidity.Separate.swap_iff
#print axioms TensorRigidity.Separate.eliminate_iff
#print axioms TensorRigidity.Separate.pivot
#print axioms TensorRigidity.Separate.independent_pivot
#print axioms TensorRigidity.Separate.choose_fiber
#print axioms TensorRigidity.Separate.matrix_left_inverse
#print axioms TensorRigidity.Separate.choose_projection_of_inverse
#print axioms TensorRigidity.Separate.choose_projection
#print axioms TensorRigidity.Separate.choose_right_projection
#print axioms TensorRigidity.Separate.choose_three_projections
#print axioms TensorRigidity.Separate.choose_projections
#print axioms TensorRigidity.Separate.normalized
#print axioms TensorRigidity.Separate.separate_three
#print axioms TensorRigidity.Sharp.chart_rational
#print axioms TensorRigidity.Sharp.sharpSum_mono
#print axioms TensorRigidity.Sharp.sharpSum_degree
#print axioms TensorRigidity.Sharp.affine_sharp_sum
#print axioms TensorRigidity.Sharp.all_centers_sharp_sum
#print axioms TensorRigidity.Sharp.affine_sharp
#print axioms TensorRigidity.Sharp.all_centers_sharp
#print axioms TensorRigidity.Sharp.affine_sharp_positive
#print axioms TensorRigidity.Sharp.all_centers_sharp_positive
#print axioms TensorRigidity.Sharp.entry_rank
#print axioms TensorRigidity.Sharp.restricted_nullity
#print axioms TensorRigidity.Sharp.differentiate_mv
#print axioms TensorRigidity.Sharp.const_mv
#print axioms TensorRigidity.Sharp.frob_constants
#print axioms TensorRigidity.Sharp.algebra_constants
#print axioms TensorRigidity.Sharp.derivative_support
#print axioms TensorRigidity.Sharp.derivative_linear
#print axioms TensorRigidity.Sharp.complement_disjoint
#print axioms TensorRigidity.Sharp.derivative_column
#print axioms TensorRigidity.Sharp.sharp_diff
#print axioms TensorRigidity.Sharp.chart_full
#print axioms TensorRigidity.Sharp.extract
#print axioms TensorRigidity.Sharp.compress_rows
#print axioms TensorRigidity.Sharp.generic_column
#print axioms TensorRigidity.Sharp.sharp_kernel
#print axioms TensorRigidity.Sharp.common_of_transitive
#print axioms TensorRigidity.Sharp.tail_zero
#print axioms TensorRigidity.Sharp.eval_form
#print axioms TensorRigidity.Sharp.linear_diagonal
#print axioms TensorRigidity.Sharp.dual_range
#print axioms TensorRigidity.Sharp.project_pair
#print axioms TensorRigidity.Sharp.sharp_support
#print axioms TensorRigidity.Sharp.vector_stage
#print axioms TensorRigidity.Sharp.const_stage
#print axioms TensorRigidity.Sharp.rectangular_count
#print axioms TensorRigidity.Sharp.system_apply
#print axioms TensorRigidity.Sharp.system_ground
#print axioms TensorRigidity.Sharp.system_project
#print axioms TensorRigidity.Sharp.peel_at
#print axioms TensorRigidity.Sharp.peel_product
#print axioms TensorRigidity.Sharp.peel_left
#print axioms TensorRigidity.Sharp.stratum_sharp
#print axioms TensorRigidity.Sharp.affine_bound
#print axioms TensorRigidity.Sharp.list_bound
#print axioms TensorRigidity.Chart.restrict_stage
#print axioms TensorRigidity.Chart.comb_stage
#print axioms TensorRigidity.Chart.read_pair
#print axioms TensorRigidity.Chart.pair_entry
#print axioms TensorRigidity.Chart.stratum
