import ModularTorus.CycleColumns
import ModularTorus.EqualityPencil
import TensorRigidity.AxisRatios
import TensorRigidity.ComplementaryPlanes
import TensorRigidity.DifferencePairs
import TensorRigidity.GridSections
import TensorRigidity.IndependentSlices
import TensorRigidity.ParallelFibres
import TensorRigidity.ParameterColumn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

#print axioms ModularTorus.CycleColumns.collision
#print axioms ModularTorus.CycleColumns.cycle
#print axioms ModularTorus.CycleColumns.constant_cols
#print axioms ModularTorus.CycleColumns.clause
#print axioms ModularTorus.CycleColumns.nae
#print axioms ModularTorus.CycleColumns.precise_cap
#print axioms ModularTorus.EqualityPencil.small_det
#print axioms ModularTorus.EqualityPencil.small_adjugate
#print axioms ModularTorus.EqualityPencil.reduced_det
#print axioms ModularTorus.EqualityPencil.clear_factors
#print axioms ModularTorus.EqualityPencil.hyperbolic_extension
#print axioms ModularTorus.EqualityPencil.equality_test
#print axioms ModularTorus.EqualityPencil.join_test
#print axioms ModularTorus.EqualityPencil.chain_arity
#print axioms TensorRigidity.AxisRatios.square_axis
#print axioms TensorRigidity.AxisRatios.distinct_ratio
#print axioms TensorRigidity.AxisRatios.ratio_zero
#print axioms TensorRigidity.ComplementaryPlanes.idempotent
#print axioms TensorRigidity.ComplementaryPlanes.transfer
#print axioms TensorRigidity.ComplementaryPlanes.five_count
#print axioms TensorRigidity.ComplementaryPlanes.six_count
#print axioms TensorRigidity.DifferencePairs.pair_budget
#print axioms TensorRigidity.DifferencePairs.strict_table
#print axioms TensorRigidity.DifferencePairs.binary_endpoint
#print axioms TensorRigidity.DifferencePairs.compressed_cost
#print axioms TensorRigidity.DifferencePairs.cubic_intersection
#print axioms TensorRigidity.GridSections.one_new_column
#print axioms TensorRigidity.GridSections.two_new_columns
#print axioms TensorRigidity.GridSections.ternary_three
#print axioms TensorRigidity.GridSections.all_large
#print axioms TensorRigidity.GridSections.codimension
#print axioms TensorRigidity.GridSections.proper_splits
#print axioms TensorRigidity.IndependentSlices.second_image
#print axioms TensorRigidity.IndependentSlices.slice_bound
#print axioms TensorRigidity.IndependentSlices.fibre_dimension
#print axioms TensorRigidity.IndependentSlices.graph_dimension
#print axioms TensorRigidity.IndependentSlices.vanishing_derivative
#print axioms TensorRigidity.ParallelFibres.count_lines
#print axioms TensorRigidity.ParallelFibres.too_many
#print axioms TensorRigidity.ParallelFibres.three_values
#print axioms TensorRigidity.ParallelFibres.two_axis_budget
#print axioms TensorRigidity.ParallelFibres.three_dimensional_kernel
#print axioms TensorRigidity.ParallelFibres.two_dimensional_kernel
#print axioms TensorRigidity.ParallelFibres.one_dimensional_kernel
#print axioms TensorRigidity.ParallelFibres.moving_support
#print axioms TensorRigidity.ParallelFibres.incidence_bound
#print axioms TensorRigidity.ParameterColumn.one_extra
#print axioms TensorRigidity.ParameterColumn.intersection
#print axioms TensorRigidity.ParameterColumn.descent
#print axioms TensorRigidity.ParameterColumn.high_rank
