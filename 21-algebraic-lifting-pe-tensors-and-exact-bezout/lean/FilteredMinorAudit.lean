import ModularTorus.BoxConvolution
import ModularTorus.QuarterCounts
import TensorRigidity.FilteredBlocks
import TensorRigidity.HiddenProducts
import TensorRigidity.KernelFiltration
import TensorRigidity.SecantDescent
import TensorRigidity.TernaryFibres
import TensorRigidity.TernaryFrameRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

#print axioms ModularTorus.BoxConvolution.count_pairs
#print axioms ModularTorus.BoxConvolution.layer_bound

#print axioms ModularTorus.QuarterCounts.inner_plane
#print axioms ModularTorus.QuarterCounts.full_row_boundary
#print axioms ModularTorus.QuarterCounts.all_splits
#print axioms ModularTorus.QuarterCounts.unrestricted_section
#print axioms ModularTorus.QuarterCounts.polynomial_tail

#print axioms TensorRigidity.FilteredBlocks.initial_minor
#print axioms TensorRigidity.FilteredBlocks.fixed_lift
#print axioms TensorRigidity.FilteredBlocks.rank_budget

#print axioms TensorRigidity.HiddenProducts.sum_relation
#print axioms TensorRigidity.HiddenProducts.factors
#print axioms TensorRigidity.HiddenProducts.recover
#print axioms TensorRigidity.HiddenProducts.symmetric_slope
#print axioms TensorRigidity.HiddenProducts.formal_diagonal
#print axioms TensorRigidity.HiddenProducts.skew_minor
#print axioms TensorRigidity.HiddenProducts.parameter_gap

#print axioms TensorRigidity.KernelFiltration.invisible
#print axioms TensorRigidity.KernelFiltration.slice_same
#print axioms TensorRigidity.KernelFiltration.full_fibre
#print axioms TensorRigidity.KernelFiltration.projection_cost
#print axioms TensorRigidity.KernelFiltration.ternary_five

#print axioms TensorRigidity.SecantDescent.complementary
#print axioms TensorRigidity.SecantDescent.diagonal_projection
#print axioms TensorRigidity.SecantDescent.square_relation
#print axioms TensorRigidity.SecantDescent.fixed_coordinates
#print axioms TensorRigidity.SecantDescent.dimension_drop

#print axioms TensorRigidity.TernaryFibres.mixed_zero
#print axioms TensorRigidity.TernaryFibres.shared_axis
#print axioms TensorRigidity.TernaryFibres.unique_line
#print axioms TensorRigidity.TernaryFibres.repeated
#print axioms TensorRigidity.TernaryFibres.rank_three_offset
#print axioms TensorRigidity.TernaryFibres.rank_two_offset
#print axioms TensorRigidity.TernaryFibres.rank_two_direction
#print axioms TensorRigidity.TernaryFibres.permutation_difference

#print axioms TensorRigidity.TernaryFrameRigidity.axis_intersection
#print axioms TensorRigidity.TernaryFrameRigidity.unique_shear
#print axioms TensorRigidity.TernaryFrameRigidity.pair_ratio
#print axioms TensorRigidity.TernaryFrameRigidity.signs
#print axioms TensorRigidity.TernaryFrameRigidity.disjoint_triples
#print axioms TensorRigidity.TernaryFrameRigidity.rank_three_direction
#print axioms TensorRigidity.TernaryFrameRigidity.parallel_exclusion
#print axioms TensorRigidity.TernaryFrameRigidity.rank_four_direction
#print axioms TensorRigidity.TernaryFrameRigidity.third_ball
