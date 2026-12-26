import ModularTorus.Cosets
import ModularTorus.Cover
import ModularTorus.FivePoints
import ModularTorus.Fourier
import ModularTorus.Product
import ModularTorus.Remainder
import ModularTorus.Residual
import ModularTorus.Sparse
import TensorRigidity.BinaryBall
import TensorRigidity.BinaryCount
import TensorRigidity.BinaryOrbit
import TensorRigidity.BinarySharp
import TensorRigidity.Elimination
import TensorRigidity.Fifth
import TensorRigidity.Incidence
import TensorRigidity.MinorCard
import TensorRigidity.NormalJet
import TensorRigidity.SwitchAssembly
import TensorRigidity.SwitchCycle
import TensorRigidity.SwitchMatrix
import TensorRigidity.SwitchRank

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
#print axioms ModularTorus.FivePoints.independent
#print axioms ModularTorus.FivePoints.capacity_three
#print axioms ModularTorus.FivePoints.rate_total
#print axioms ModularTorus.FivePoints.axis_card
#print axioms ModularTorus.FivePoints.cube_card
#print axioms ModularTorus.FivePoints.count_load
#print axioms ModularTorus.FivePoints.axis_injective
#print axioms ModularTorus.FivePoints.spectral_coordinates
#print axioms ModularTorus.FivePoints.axis_bound
#print axioms ModularTorus.FivePoints.spectral_energy
#print axioms ModularTorus.FivePoints.exact_size
#print axioms ModularTorus.FivePoints.single_peak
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
#print axioms ModularTorus.complete_second
#print axioms ModularTorus.complete_fourth
#print axioms ModularTorus.residual_moment
#print axioms ModularTorus.residual_bound
#print axioms ModularTorus.ternary_peak
#print axioms ModularTorus.floor_peak
#print axioms ModularTorus.fractional_fourth
#print axioms ModularTorus.singleton_diagonal
#print axioms ModularTorus.product_defect
#print axioms ModularTorus.unordered_bound
#print axioms ModularTorus.five_force_three
#print axioms TensorRigidity.Binary.diagonal_drop
#print axioms TensorRigidity.Binary.stabilize
#print axioms TensorRigidity.Binary.affine_ball
#print axioms TensorRigidity.Binary.stage_product
#print axioms TensorRigidity.Binary.erase_degree
#print axioms TensorRigidity.Binary.squarefree
#print axioms TensorRigidity.Binary.binary_card
#print axioms TensorRigidity.Binary.bit
#print axioms TensorRigidity.Binary.orbit_sum
#print axioms TensorRigidity.Binary.shift_col
#print axioms TensorRigidity.Binary.shift_entry
#print axioms TensorRigidity.Binary.fixed_repeat
#print axioms TensorRigidity.Binary.singular_sum
#print axioms TensorRigidity.Binary.array_zero
#print axioms TensorRigidity.Binary.pureDiagonal_apply
#print axioms TensorRigidity.Binary.pureDiagonal_constant
#print axioms TensorRigidity.Binary.pureDiagonal_invariant
#print axioms TensorRigidity.Binary.flat_diagonal_entry
#print axioms TensorRigidity.Binary.pureDiagonal_rank
#print axioms TensorRigidity.Binary.pureDiagonal_count
#print axioms TensorRigidity.Binary.affine_maximum
#print axioms TensorRigidity.Elimination.recover
#print axioms TensorRigidity.Elimination.unique_lift
#print axioms TensorRigidity.Elimination.recurrence
#print axioms TensorRigidity.Fifth.last_turn
#print axioms TensorRigidity.Fifth.closed_diff
#print axioms TensorRigidity.Fifth.orbit_vanish
#print axioms TensorRigidity.Fifth.away
#print axioms TensorRigidity.Fifth.cyclic_coefficient
#print axioms TensorRigidity.Fifth.differential_relation
#print axioms TensorRigidity.Fifth.normalized_descent
#print axioms TensorRigidity.Incidence.weighted_sections
#print axioms TensorRigidity.Incidence.residual_curve
#print axioms TensorRigidity.Incidence.ternary_plane
#print axioms TensorRigidity.Incidence.cluster
#print axioms TensorRigidity.Incidence.residual_surface
#print axioms TensorRigidity.Minor.one_stage
#print axioms TensorRigidity.Minor.coord_stage
#print axioms TensorRigidity.Minor.stage_linear
#print axioms TensorRigidity.Minor.stage_stable_product
#print axioms TensorRigidity.Minor.stage_full
#print axioms TensorRigidity.Minor.stage_monomials
#print axioms TensorRigidity.Minor.card_of_stage
#print axioms TensorRigidity.NormalJet.normal_product
#print axioms TensorRigidity.NormalJet.second_zero
#print axioms TensorRigidity.NormalJet.differential_test
#print axioms TensorRigidity.NormalJet.stationary
#print axioms TensorRigidity.Switch.switch_eq
#print axioms TensorRigidity.Switch.independent
#print axioms TensorRigidity.Switch.rank_eq_of_hubs
#print axioms TensorRigidity.Switch.reduced_full
#print axioms TensorRigidity.Switch.switch_rank
#print axioms TensorRigidity.Switch.pencil_sum
#print axioms TensorRigidity.Switch.switch_iff
#print axioms TensorRigidity.Switch.select_injective
#print axioms TensorRigidity.Switch.cycles_constant
#print axioms TensorRigidity.Switch.allowed_iff
#print axioms TensorRigidity.Switch.decode_eq
#print axioms TensorRigidity.Switch.entry_of_rank
#print axioms TensorRigidity.Switch.rank_of_axes
#print axioms TensorRigidity.Switch.pure_column
#print axioms TensorRigidity.Switch.full_allowed
#print axioms TensorRigidity.Switch.full_clause
#print axioms TensorRigidity.Switch.full_select
#print axioms TensorRigidity.Switch.full_iff
#print axioms TensorRigidity.Switch.assignment_iff
#print axioms TensorRigidity.Switch.pivot_rank
#print axioms TensorRigidity.Switch.pivot_card
#print axioms TensorRigidity.Switch.pivot_ne
#print axioms TensorRigidity.Switch.pivot_entry
#print axioms TensorRigidity.Switch.pivot_cover
#print axioms TensorRigidity.Switch.update_rank
#print axioms TensorRigidity.Switch.numerator_entry
#print axioms TensorRigidity.Switch.scale_entry
#print axioms TensorRigidity.Switch.update_independent
