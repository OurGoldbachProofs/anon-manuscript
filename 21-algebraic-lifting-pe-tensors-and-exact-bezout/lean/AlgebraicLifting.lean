import AlgebraicLifting.CharTwo.AllGraphs
import AlgebraicLifting.CharTwo.Assembly
import AlgebraicLifting.CharTwo.Binary
import AlgebraicLifting.CharTwo.BorderedRank
import AlgebraicLifting.CharTwo.Budget
import AlgebraicLifting.CharTwo.ChartJacobian
import AlgebraicLifting.CharTwo.Closed
import AlgebraicLifting.CharTwo.Compression
import AlgebraicLifting.CharTwo.Costs
import AlgebraicLifting.CharTwo.Count
import AlgebraicLifting.CharTwo.Cover
import AlgebraicLifting.CharTwo.CramerChart
import AlgebraicLifting.CharTwo.Diagonal
import AlgebraicLifting.CharTwo.EvenQDeterminant
import AlgebraicLifting.CharTwo.EvenQIdentity
import AlgebraicLifting.CharTwo.EvenQMaximum
import AlgebraicLifting.CharTwo.EvenQTransfer
import AlgebraicLifting.CharTwo.Fibers
import AlgebraicLifting.CharTwo.FourierBlock
import AlgebraicLifting.CharTwo.FourierProof
import AlgebraicLifting.CharTwo.FourierTrace
import AlgebraicLifting.CharTwo.FrequencyChart
import AlgebraicLifting.CharTwo.Generic
import AlgebraicLifting.CharTwo.Graph
import AlgebraicLifting.CharTwo.GraphAlgebra
import AlgebraicLifting.CharTwo.GraphCopy
import AlgebraicLifting.CharTwo.GraphLift
import AlgebraicLifting.CharTwo.GraphReduce
import AlgebraicLifting.CharTwo.GraphSchur
import AlgebraicLifting.CharTwo.Isotropic
import AlgebraicLifting.CharTwo.Local
import AlgebraicLifting.CharTwo.Net
import AlgebraicLifting.CharTwo.Peel
import AlgebraicLifting.CharTwo.Phase
import AlgebraicLifting.CharTwo.Pivot
import AlgebraicLifting.CharTwo.PointCount
import AlgebraicLifting.CharTwo.PointCountProof
import AlgebraicLifting.CharTwo.Principal
import AlgebraicLifting.CharTwo.Rigidity
import AlgebraicLifting.CharTwo.RowChoice
import AlgebraicLifting.CharTwo.Schur
import AlgebraicLifting.CharTwo.Selection
import AlgebraicLifting.CharTwo.Shifts
import AlgebraicLifting.CharTwo.Sieve
import AlgebraicLifting.CharTwo.Support
import AlgebraicLifting.Core.Block
import AlgebraicLifting.Core.CoordinateField
import AlgebraicLifting.Core.CosetBounds
import AlgebraicLifting.Core.CosetSpectrum
import AlgebraicLifting.Core.EqualityBound
import AlgebraicLifting.Core.EqualityExistence
import AlgebraicLifting.Core.EqualityFamily
import AlgebraicLifting.Core.EqualityFrobenius
import AlgebraicLifting.Core.EqualityInterpolation
import AlgebraicLifting.Core.EqualityTower
import AlgebraicLifting.Core.Exact
import AlgebraicLifting.Core.F64Area
import AlgebraicLifting.Core.F64Coefficients
import AlgebraicLifting.Core.F64Field
import AlgebraicLifting.Core.F64Fourier
import AlgebraicLifting.Core.F64Hull
import AlgebraicLifting.Core.F64Polynomial
import AlgebraicLifting.Core.F64Quotient
import AlgebraicLifting.Core.F64Rigidity
import AlgebraicLifting.Core.F64Spectrum
import AlgebraicLifting.Core.F64System
import AlgebraicLifting.Core.F64Table
import AlgebraicLifting.Core.F64Torus
import AlgebraicLifting.Core.Frobenius
import AlgebraicLifting.Core.GenericSlice
import AlgebraicLifting.Core.GenericSystem
import AlgebraicLifting.Core.GridDegree
import AlgebraicLifting.Core.Height
import AlgebraicLifting.Core.HenselLift
import AlgebraicLifting.Core.IsolatedBound
import AlgebraicLifting.Core.Isolation
import AlgebraicLifting.Core.JetIndependence
import AlgebraicLifting.Core.LatticeSimplex
import AlgebraicLifting.Core.MonomialBound
import AlgebraicLifting.Core.ParameterGrowth
import AlgebraicLifting.Core.PencilLift
import AlgebraicLifting.Core.Selection
import AlgebraicLifting.Core.SmoothFiberBound
import AlgebraicLifting.Core.SpectralCover
import AlgebraicLifting.Core.Torus
import AlgebraicLifting.Core.Transfer
import AlgebraicLifting.Core.UnroundedWeighted
import AlgebraicLifting.Core.WeightedGrowth
import AlgebraicLifting.OddTensor.Asymptotic
import AlgebraicLifting.OddTensor.BaseChange
import AlgebraicLifting.OddTensor.Bridge
import AlgebraicLifting.OddTensor.ChartFree
import AlgebraicLifting.OddTensor.Count
import AlgebraicLifting.OddTensor.CounterexampleIntransitive
import AlgebraicLifting.OddTensor.CounterexampleOrbit
import AlgebraicLifting.OddTensor.Cramer
import AlgebraicLifting.OddTensor.Examples
import AlgebraicLifting.OddTensor.Fiber
import AlgebraicLifting.OddTensor.GroupAlgebra
import AlgebraicLifting.OddTensor.GroupAlgebraAction
import AlgebraicLifting.OddTensor.Hamming
import AlgebraicLifting.OddTensor.LiftBasics
import AlgebraicLifting.OddTensor.LiftClassification
import AlgebraicLifting.OddTensor.LiftCongruence
import AlgebraicLifting.OddTensor.LiftDirection
import AlgebraicLifting.OddTensor.LiftEven
import AlgebraicLifting.OddTensor.LiftExterior
import AlgebraicLifting.OddTensor.LiftForm
import AlgebraicLifting.OddTensor.LiftOdd
import AlgebraicLifting.OddTensor.LiftRational
import AlgebraicLifting.OddTensor.LiftRestriction
import AlgebraicLifting.OddTensor.LiftShear
import AlgebraicLifting.OddTensor.LiftTests
import AlgebraicLifting.OddTensor.LiftWitnesses
import AlgebraicLifting.OddTensor.LinearDensity
import AlgebraicLifting.OddTensor.MergedCharts
import AlgebraicLifting.OddTensor.Multinomial
import AlgebraicLifting.OddTensor.Orbit
import AlgebraicLifting.OddTensor.RankOne
import AlgebraicLifting.OddTensor.RankOneSupport
import AlgebraicLifting.OddTensor.ReducedColumns
import AlgebraicLifting.OddTensor.ReducedCount
import AlgebraicLifting.OddTensor.SylowCancellation
import AlgebraicLifting.OddTensor.SylowCriterion
import AlgebraicLifting.OddTensor.SylowDimension
import AlgebraicLifting.OddTensor.SylowRigidity
import AlgebraicLifting.OddTensor.TensorBounds
import AlgebraicLifting.OddTensor.Transitive

/-!
# Algebraic lifting

* Core: deformations, grid sections, weighted degree and torus spectra.
* OddTensor: orbit cancellation, rank loci, determinant lifts and group algebras.
* CharTwo: symmetric pencils, frequency counts and directed binary selection.

The following commands audit each named result once, in module order,
then check the remaining public theorem declarations generated by Lean.
-/

#print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.interchange  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.spanOrthog  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.spanIso  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.restrictGood
#print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.selectLarge  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.universalBinary  #print axioms AlgebraicLifting.CharTwo.Frequency.largeField  #print axioms AlgebraicLifting.CharTwo.Frequency.reducedBinary
#print axioms AlgebraicLifting.CharTwo.Frequency.universalBinary  #print axioms AlgebraicLifting.CharTwo.Transfer.endpoint  #print axioms AlgebraicLifting.CharTwo.Transfer.descend  #print axioms AlgebraicLifting.CharTwo.Transfer.mapPoly
#print axioms AlgebraicLifting.CharTwo.Transfer.evaluation  #print axioms AlgebraicLifting.CharTwo.Transfer.specializes  #print axioms AlgebraicLifting.CharTwo.Transfer.binaryMax  #print axioms AlgebraicLifting.CharTwo.Transfer.binaryDet
#print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.span_of_rank  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.principalKernel  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.principal_of_basis  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.extendLower
#print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.selectPrincipal  #print axioms AlgebraicLifting.CharTwo.Frequency.budgetBound  #print axioms AlgebraicLifting.CharTwo.Frequency.incompatible  #print axioms AlgebraicLifting.CharTwo.Frequency.Chart.quadratic
#print axioms AlgebraicLifting.CharTwo.Frequency.Chart.detDegree  #print axioms AlgebraicLifting.CharTwo.Frequency.Chart.equationsDegree  #print axioms AlgebraicLifting.CharTwo.Frequency.Chart.numeratorDegree  #print axioms AlgebraicLifting.CharTwo.Frequency.Chart.constantDegree
#print axioms AlgebraicLifting.CharTwo.Frequency.Chart.evalEquations  #print axioms AlgebraicLifting.CharTwo.Frequency.Chart.jacobian  #print axioms AlgebraicLifting.CharTwo.Frequency.universalBinary_closed  #print axioms AlgebraicLifting.CharTwo.Frequency.compression
#print axioms AlgebraicLifting.CharTwo.Frequency.pointCount_pow  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.stratum_bound  #print axioms AlgebraicLifting.CharTwo.Frequency.uniformPointCount_explicit  #print axioms AlgebraicLifting.CharTwo.Frequency.uniformPointCount_compressed
#print axioms AlgebraicLifting.CharTwo.Frequency.uniformPointCount_proved  #print axioms AlgebraicLifting.CharTwo.Transfer.allowance  #print axioms AlgebraicLifting.CharTwo.Transfer.absorb  #print axioms AlgebraicLifting.CharTwo.Transfer.degreesFit
#print axioms AlgebraicLifting.CharTwo.Transfer.manyValues  #print axioms AlgebraicLifting.CharTwo.Transfer.mergeCosts  #print axioms AlgebraicLifting.CharTwo.Directed.Model.choices  #print axioms AlgebraicLifting.CharTwo.Directed.Model.last
#print axioms AlgebraicLifting.CharTwo.Transfer.Family.constantOff  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.pivotFixed  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.rankMono  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.share
#print axioms AlgebraicLifting.CharTwo.Transfer.Family.uniqueOutside  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.fiber  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.coverBound  #print axioms AlgebraicLifting.CharTwo.Frequency.Chart.cramerRelation
#print axioms AlgebraicLifting.CharTwo.Frequency.phaseSymmetric  #print axioms AlgebraicLifting.CharTwo.Frequency.phaseDiagonal  #print axioms AlgebraicLifting.CharTwo.Frequency.diagonalCancellation  #print axioms AlgebraicLifting.CharTwo.Frequency.inclusionExponent
#print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.det_scaled_rows  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.row_cofactor  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.det_rank_one  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.derivative_det
#print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.degree_linear  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.linear_symmetric  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.diagonal_sum  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.contract_diagonal
#print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.formal_identity  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.evenQIdentity  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.transfer_family  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.map_lifted
#print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.on_grid  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.rank_specialization  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.maximum_rank  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.correction_vanishes
#print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.rootDiag_sq  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.correction_symm  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.correction_eval  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.eval_linear
#print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.transfer_det  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.transfer_rank  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.symmetric  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.diagonal
#print axioms AlgebraicLifting.CharTwo.Transfer.Family.specialize  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.exactFiber  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.expansion  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.sqterm
#print axioms AlgebraicLifting.CharTwo.Frequency.Model.phase_eq  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.ceq  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.eliminate  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.cpos
#print axioms AlgebraicLifting.CharTwo.Frequency.Model.cost_nonneg  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.total  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.point  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.estimate
#print axioms AlgebraicLifting.CharTwo.Frequency.sqadd  #print axioms AlgebraicLifting.CharTwo.Frequency.coords  #print axioms AlgebraicLifting.CharTwo.Frequency.quad  #print axioms AlgebraicLifting.CharTwo.Frequency.Blocks.front_zero
#print axioms AlgebraicLifting.CharTwo.Frequency.Blocks.back_zero  #print axioms AlgebraicLifting.CharTwo.Frequency.support_sum  #print axioms AlgebraicLifting.CharTwo.Frequency.output_sum  #print axioms AlgebraicLifting.CharTwo.Frequency.value_quad
#print axioms AlgebraicLifting.CharTwo.Frequency.value_inj  #print axioms AlgebraicLifting.CharTwo.Frequency.Layout.injective  #print axioms AlgebraicLifting.CharTwo.Frequency.Layout.total_zero  #print axioms AlgebraicLifting.CharTwo.Frequency.Layout.bottom
#print axioms AlgebraicLifting.CharTwo.Frequency.Layout.top  #print axioms AlgebraicLifting.CharTwo.Frequency.Layout.good  #print axioms AlgebraicLifting.CharTwo.Frequency.uniformFourier_proved  #print axioms AlgebraicLifting.CharTwo.Frequency.χ_zero
#print axioms AlgebraicLifting.CharTwo.Frequency.χ_abs  #print axioms AlgebraicLifting.CharTwo.Frequency.χ_add  #print axioms AlgebraicLifting.CharTwo.Frequency.χ_sq  #print axioms AlgebraicLifting.CharTwo.Frequency.roots
#print axioms AlgebraicLifting.CharTwo.Frequency.cancel_shift  #print axioms AlgebraicLifting.CharTwo.Frequency.flip  #print axioms AlgebraicLifting.CharTwo.Frequency.orth  #print axioms AlgebraicLifting.CharTwo.Frequency.ker_count
#print axioms AlgebraicLifting.CharTwo.Frequency.bil_zero  #print axioms AlgebraicLifting.CharTwo.Frequency.bil_bound  #print axioms AlgebraicLifting.CharTwo.Frequency.splitSum  #print axioms AlgebraicLifting.CharTwo.Frequency.splitDot
#print axioms AlgebraicLifting.CharTwo.Frequency.border  #print axioms AlgebraicLifting.CharTwo.Frequency.base_range  #print axioms AlgebraicLifting.CharTwo.Frequency.border_value  #print axioms AlgebraicLifting.CharTwo.Frequency.ranks
#print axioms AlgebraicLifting.CharTwo.Frequency.gated_bound  #print axioms AlgebraicLifting.CharTwo.Frequency.orth1  #print axioms AlgebraicLifting.CharTwo.Frequency.mask_bound  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.block_fixed
#print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.column_eval  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.column_degree  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.eval_block  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.system_zero
#print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.fiber_bound  #print axioms AlgebraicLifting.CharTwo.Directed.Net.arithmetic  #print axioms AlgebraicLifting.CharTwo.Directed.Net.acyclic  #print axioms AlgebraicLifting.CharTwo.Directed.Net.selectAux
#print axioms AlgebraicLifting.CharTwo.Directed.Net.select  #print axioms AlgebraicLifting.CharTwo.Graph.row_linear  #print axioms AlgebraicLifting.CharTwo.Graph.pair_row_left  #print axioms AlgebraicLifting.CharTwo.Graph.pair_row_right
#print axioms AlgebraicLifting.CharTwo.Graph.Data.aligned_linear  #print axioms AlgebraicLifting.CharTwo.Graph.Data.satisfies_linear  #print axioms AlgebraicLifting.CharTwo.Graph.Data.witness  #print axioms AlgebraicLifting.CharTwo.Graph.Data.totalPair
#print axioms AlgebraicLifting.CharTwo.Graph.Data.localPair  #print axioms AlgebraicLifting.CharTwo.Graph.Data.selectEndpoint  #print axioms AlgebraicLifting.CharTwo.Graph.binaryDescent  #print axioms AlgebraicLifting.CharTwo.Graph.pair_smul_left
#print axioms AlgebraicLifting.CharTwo.Graph.pair_smul_right  #print axioms AlgebraicLifting.CharTwo.Graph.graphIsotropic  #print axioms AlgebraicLifting.CharTwo.Graph.graphQuadricRemainder  #print axioms AlgebraicLifting.CharTwo.Graph.graphQuadric
#print axioms AlgebraicLifting.CharTwo.Graph.graphDet  #print axioms AlgebraicLifting.CharTwo.Graph.graphDisjoint  #print axioms AlgebraicLifting.CharTwo.Graph.graphProduct  #print axioms AlgebraicLifting.CharTwo.Graph.schurReciprocity
#print axioms AlgebraicLifting.CharTwo.Graph.mix_twice  #print axioms AlgebraicLifting.CharTwo.Graph.mix_ne_zero  #print axioms AlgebraicLifting.CharTwo.Graph.graphInterpolate  #print axioms AlgebraicLifting.CharTwo.Graph.samePair
#print axioms AlgebraicLifting.CharTwo.Graph.endpointPair  #print axioms AlgebraicLifting.CharTwo.Graph.rescale  #print axioms AlgebraicLifting.CharTwo.Graph.Data.row_smul  #print axioms AlgebraicLifting.CharTwo.Graph.Data.satisfies_smul
#print axioms AlgebraicLifting.CharTwo.Graph.Data.normalized  #print axioms AlgebraicLifting.CharTwo.Graph.Data.zeroType  #print axioms AlgebraicLifting.CharTwo.Graph.Data.oneType  #print axioms AlgebraicLifting.CharTwo.Graph.Data.support_of_solution
#print axioms AlgebraicLifting.CharTwo.Graph.Data.recover  #print axioms AlgebraicLifting.CharTwo.Graph.Data.recover_scaled  #print axioms AlgebraicLifting.CharTwo.Graph.Data.copyInjection  #print axioms AlgebraicLifting.CharTwo.Graph.Data.copyBound
#print axioms AlgebraicLifting.CharTwo.Graph.decompose  #print axioms AlgebraicLifting.CharTwo.Graph.prolong_vecMap  #print axioms AlgebraicLifting.CharTwo.Graph.prolong_inv  #print axioms AlgebraicLifting.CharTwo.Graph.extend_apply
#print axioms AlgebraicLifting.CharTwo.Graph.extend_symp  #print axioms AlgebraicLifting.CharTwo.Graph.vecMap_row  #print axioms AlgebraicLifting.CharTwo.Graph.vecMap_graph  #print axioms AlgebraicLifting.CharTwo.Graph.Data.restrictGood
#print axioms AlgebraicLifting.CharTwo.Graph.binaryBaseDescent  #print axioms AlgebraicLifting.CharTwo.Graph.Data.row_mul  #print axioms AlgebraicLifting.CharTwo.Graph.Data.row_sub  #print axioms AlgebraicLifting.CharTwo.Graph.Data.row_one
#print axioms AlgebraicLifting.CharTwo.Graph.Data.row_diagonal  #print axioms AlgebraicLifting.CharTwo.Graph.Data.graphShift  #print axioms AlgebraicLifting.CharTwo.Graph.Data.split_exists  #print axioms AlgebraicLifting.CharTwo.Graph.Data.split_row
#print axioms AlgebraicLifting.CharTwo.Graph.Data.split_left  #print axioms AlgebraicLifting.CharTwo.Graph.Data.normalized_good  #print axioms AlgebraicLifting.CharTwo.Graph.Data.zero_symmetric  #print axioms AlgebraicLifting.CharTwo.Graph.Data.pivot_symm
#print axioms AlgebraicLifting.CharTwo.Graph.Data.split_right  #print axioms AlgebraicLifting.CharTwo.Graph.Data.pivot_solve  #print axioms AlgebraicLifting.CharTwo.Graph.Data.reduced_row  #print axioms AlgebraicLifting.CharTwo.Graph.Data.lift_reduced
#print axioms AlgebraicLifting.CharTwo.Graph.Data.find_pivot  #print axioms AlgebraicLifting.CharTwo.Graph.Data.reduce  #print axioms AlgebraicLifting.CharTwo.Graph.bordered_det  #print axioms AlgebraicLifting.CharTwo.Graph.schurZero
#print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.aligned_linear  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.satisfies_linear  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.witness  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.localPair
#print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.selectEndpoint  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.binaryDescent  #print axioms AlgebraicLifting.CharTwo.Transfer.liftSym  #print axioms AlgebraicLifting.CharTwo.Transfer.liftAdd
#print axioms AlgebraicLifting.CharTwo.Transfer.bit_sq  #print axioms AlgebraicLifting.CharTwo.Transfer.liftBit  #print axioms AlgebraicLifting.CharTwo.Transfer.liftPlane  #print axioms AlgebraicLifting.CharTwo.Transfer.smallDet
#print axioms AlgebraicLifting.CharTwo.Transfer.detQuadratic  #print axioms AlgebraicLifting.CharTwo.Transfer.detAffine  #print axioms AlgebraicLifting.CharTwo.Directed.Net.coord  #print axioms AlgebraicLifting.CharTwo.Directed.Net.sqadd
#print axioms AlgebraicLifting.CharTwo.Directed.Net.coords  #print axioms AlgebraicLifting.CharTwo.Directed.Net.quad  #print axioms AlgebraicLifting.CharTwo.Directed.Net.valid  #print axioms AlgebraicLifting.CharTwo.Directed.Model.relation
#print axioms AlgebraicLifting.CharTwo.Directed.Model.step  #print axioms AlgebraicLifting.CharTwo.Directed.Model.extendBasis  #print axioms AlgebraicLifting.CharTwo.Directed.Model.uAdd  #print axioms AlgebraicLifting.CharTwo.Directed.Model.lowZero
#print axioms AlgebraicLifting.CharTwo.Directed.Model.sym  #print axioms AlgebraicLifting.CharTwo.Directed.Model.phase  #print axioms AlgebraicLifting.CharTwo.Directed.Model.hd  #print axioms AlgebraicLifting.CharTwo.Directed.Model.changePhase
#print axioms AlgebraicLifting.CharTwo.Directed.Model.finalBound  #print axioms AlgebraicLifting.CharTwo.Directed.Model.expand  #print axioms AlgebraicLifting.CharTwo.Directed.Net.obstruction  #print axioms AlgebraicLifting.CharTwo.Directed.Net.express
#print axioms AlgebraicLifting.CharTwo.Directed.Net.liftReduced  #print axioms AlgebraicLifting.CharTwo.Frequency.countByFibers  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.chart_bound  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.sum_free
#print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.stratum_sharp  #print axioms AlgebraicLifting.CharTwo.Transfer.rowBasis  #print axioms AlgebraicLifting.CharTwo.Transfer.principal  #print axioms AlgebraicLifting.CharTwo.Transfer.minor_le
#print axioms AlgebraicLifting.CharTwo.Transfer.map_rank  #print axioms AlgebraicLifting.CharTwo.Transfer.plane  #print axioms AlgebraicLifting.CharTwo.Transfer.oddExample  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.bound
#print axioms AlgebraicLifting.CharTwo.Transfer.Family.diagonalRigidity  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.selectRows  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.Selected.extend_eq  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.D_component
#print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.selected_unique  #print axioms AlgebraicLifting.CharTwo.Transfer.substDegree  #print axioms AlgebraicLifting.CharTwo.Transfer.detTotal  #print axioms AlgebraicLifting.CharTwo.Transfer.schurDegree
#print axioms AlgebraicLifting.CharTwo.Transfer.identitySchur  #print axioms AlgebraicLifting.CharTwo.Transfer.schurSimple  #print axioms AlgebraicLifting.CharTwo.Transfer.Selection.polar  #print axioms AlgebraicLifting.CharTwo.Transfer.Selection.correctionPolar
#print axioms AlgebraicLifting.CharTwo.Transfer.Selection.rowAdd  #print axioms AlgebraicLifting.CharTwo.Transfer.Selection.correctionZero  #print axioms AlgebraicLifting.CharTwo.Transfer.Selection.universalRestricted  #print axioms AlgebraicLifting.CharTwo.Directed.Model.shiftSum
#print axioms AlgebraicLifting.CharTwo.Directed.Model.vanish  #print axioms AlgebraicLifting.CharTwo.Directed.Model.distinguish  #print axioms AlgebraicLifting.CharTwo.Directed.Model.sumStep  #print axioms AlgebraicLifting.CharTwo.Directed.Model.peeling
#print axioms AlgebraicLifting.CharTwo.Directed.Model.count  #print axioms AlgebraicLifting.CharTwo.Directed.Net.subDAG  #print axioms AlgebraicLifting.CharTwo.Directed.Net.solScale  #print axioms AlgebraicLifting.CharTwo.Directed.Net.solRestrict
#print axioms AlgebraicLifting.CharTwo.Directed.Net.recover  #print axioms AlgebraicLifting.CharTwo.Directed.Net.supportBound  #print axioms AlgebraicLifting.Core.freezeDegree  #print axioms AlgebraicLifting.Core.evalFreeze
#print axioms AlgebraicLifting.Core.derivFreeze  #print axioms AlgebraicLifting.Core.blockBezout  #print axioms AlgebraicLifting.Core.coords_generate  #print axioms AlgebraicLifting.Core.coords_eval
#print axioms AlgebraicLifting.Core.coords_zero  #print axioms AlgebraicLifting.Core.trdeg_free  #print axioms AlgebraicLifting.Core.Spectrum.label_card  #print axioms AlgebraicLifting.Core.Spectrum.label_eq
#print axioms AlgebraicLifting.Core.Spectrum.hits_load  #print axioms AlgebraicLifting.Core.Spectrum.cosetCap  #print axioms AlgebraicLifting.Core.Spectrum.spectralBounds  #print axioms AlgebraicLifting.Core.Spectrum.deficit_sum
#print axioms AlgebraicLifting.Core.Spectrum.characterBound  #print axioms AlgebraicLifting.Core.Spectrum.parseval  #print axioms AlgebraicLifting.Core.Spectrum.energyFormula  #print axioms AlgebraicLifting.Core.Spectrum.energyBound
#print axioms AlgebraicLifting.Core.Spectrum.load_sum  #print axioms AlgebraicLifting.Core.Spectrum.load_coeff  #print axioms AlgebraicLifting.Core.Spectrum.one_missing  #print axioms AlgebraicLifting.Core.Equality.weight_folded
#print axioms AlgebraicLifting.Core.Equality.cast_folded  #print axioms AlgebraicLifting.Core.Equality.fold_support  #print axioms AlgebraicLifting.Core.Equality.original_equation  #print axioms AlgebraicLifting.Core.Equality.bound
#print axioms AlgebraicLifting.Core.Equality.rigid  #print axioms AlgebraicLifting.Core.Equality.every_prime_power  #print axioms AlgebraicLifting.Core.Equality.tag_card  #print axioms AlgebraicLifting.Core.Equality.tag_pow
#print axioms AlgebraicLifting.Core.Equality.representatives  #print axioms AlgebraicLifting.Core.Equality.fiber_size  #print axioms AlgebraicLifting.Core.Equality.total_size  #print axioms AlgebraicLifting.Core.Equality.fixed_iff
#print axioms AlgebraicLifting.Core.Equality.affine_injective  #print axioms AlgebraicLifting.Core.Equality.normalize_iff  #print axioms AlgebraicLifting.Core.Equality.residual_iff  #print axioms AlgebraicLifting.Core.Equality.card_cast
#print axioms AlgebraicLifting.Core.Equality.divisor_cast  #print axioms AlgebraicLifting.Core.Equality.tag_injective  #print axioms AlgebraicLifting.Core.Equality.orthogonal  #print axioms AlgebraicLifting.Core.Equality.indicator
#print axioms AlgebraicLifting.Core.Equality.interpolate  #print axioms AlgebraicLifting.Core.Equality.offset_none  #print axioms AlgebraicLifting.Core.Equality.offset_some  #print axioms AlgebraicLifting.Core.Equality.shifted_interpolate
#print axioms AlgebraicLifting.Core.Equality.tower_dvd  #print axioms AlgebraicLifting.Core.Equality.subfield_tag  #print axioms AlgebraicLifting.Core.Equality.admissible_of_subfield  #print axioms AlgebraicLifting.Core.Equality.tower_equality
#print axioms AlgebraicLifting.Core.Equality.prime_power_family  #print axioms AlgebraicLifting.Core.sparseFamilyBound  #print axioms AlgebraicLifting.Core.weightFinite  #print axioms AlgebraicLifting.Core.weightedFamilyBound
#print axioms AlgebraicLifting.Core.finiteOfFamily  #print axioms AlgebraicLifting.Core.weightedFiberBound  #print axioms AlgebraicLifting.Core.strictWeightedBound  #print axioms AlgebraicLifting.Core.exactBezout
#print axioms AlgebraicLifting.Core.exactFamilyBound  #print axioms AlgebraicLifting.Core.rowDegreeBound  #print axioms AlgebraicLifting.Core.F64.square_area  #print axioms AlgebraicLifting.Core.F64.square_finite
#print axioms AlgebraicLifting.Core.F64.boundary_null  #print axioms AlgebraicLifting.Core.F64.corner_measurable  #print axioms AlgebraicLifting.Core.F64.corner_union  #print axioms AlgebraicLifting.Core.F64.reflected_area
#print axioms AlgebraicLifting.Core.F64.corner_area  #print axioms AlgebraicLifting.Core.F64.pentagon_area  #print axioms AlgebraicLifting.Core.F64.double_pentagon  #print axioms AlgebraicLifting.Core.F64.mixed_volume
#print axioms AlgebraicLifting.Core.F64.Table.bit_xor  #print axioms AlgebraicLifting.Core.F64.Table.xor_decode  #print axioms AlgebraicLifting.Core.F64.Table.advance  #print axioms AlgebraicLifting.Core.F64.Table.word_decode
#print axioms AlgebraicLifting.Core.F64.Table.line_decode  #print axioms AlgebraicLifting.Core.F64.Table.square_decode  #print axioms AlgebraicLifting.Core.F64.Table.shift_decode  #print axioms AlgebraicLifting.Core.F64.Table.cell_decode
#print axioms AlgebraicLifting.Core.F64.Table.polynomial  #print axioms AlgebraicLifting.Core.F64.Table.zero_decode  #print axioms AlgebraicLifting.Core.F64.Table.decode_injective  #print axioms AlgebraicLifting.Core.F64.Table.residual_decode
#print axioms AlgebraicLifting.Core.F64.Table.accept_iff  #print axioms AlgebraicLifting.Core.F64.Table.root_index  #print axioms AlgebraicLifting.Core.F64.Table.table_sound  #print axioms AlgebraicLifting.Core.F64.degree
#print axioms AlgebraicLifting.Core.F64.rel  #print axioms AlgebraicLifting.Core.F64.g8  #print axioms AlgebraicLifting.Core.F64.g16  #print axioms AlgebraicLifting.Core.F64.g32
#print axioms AlgebraicLifting.Core.F64.g64  #print axioms AlgebraicLifting.Core.F64.irreducible  #print axioms AlgebraicLifting.Core.F64.card  #print axioms AlgebraicLifting.Core.F64.gn
#print axioms AlgebraicLifting.Core.F64.g63  #print axioms AlgebraicLifting.Core.F64.order  #print axioms AlgebraicLifting.Core.F64.primω  #print axioms AlgebraicLifting.Core.F64.tag_inj
#print axioms AlgebraicLifting.Core.F64.tag_pow  #print axioms AlgebraicLifting.Core.F64.tag_ne  #print axioms AlgebraicLifting.Core.F64.label_exists  #print axioms AlgebraicLifting.Core.F64.scale_ne
#print axioms AlgebraicLifting.Core.F64.scale_tag  #print axioms AlgebraicLifting.Core.F64.geom_mul  #print axioms AlgebraicLifting.Core.F64.geom_one  #print axioms AlgebraicLifting.Core.F64.geom_tag
#print axioms AlgebraicLifting.Core.F64.dft_ne  #print axioms AlgebraicLifting.Core.F64.fourier  #print axioms AlgebraicLifting.Core.F64.coeff_ne  #print axioms AlgebraicLifting.Core.F64.bivariate
#print axioms AlgebraicLifting.Core.F64.cross_eval  #print axioms AlgebraicLifting.Core.F64.coeff_const  #print axioms AlgebraicLifting.Core.F64.coeff_diag  #print axioms AlgebraicLifting.Core.F64.coeff_cross
#print axioms AlgebraicLifting.Core.F64.convex_pentagon  #print axioms AlgebraicLifting.Core.F64.pentagon_min  #print axioms AlgebraicLifting.Core.F64.hull_minkowski  #print axioms AlgebraicLifting.Core.F64.support_pair
#print axioms AlgebraicLifting.Core.F64.newton_eq  #print axioms AlgebraicLifting.Core.F64.value_ne  #print axioms AlgebraicLifting.Core.F64.row_eval  #print axioms AlgebraicLifting.Core.F64.poly_eval
#print axioms AlgebraicLifting.Core.F64.power_inj  #print axioms AlgebraicLifting.Core.F64.poly_support  #print axioms AlgebraicLifting.Core.F64.terms  #print axioms AlgebraicLifting.Core.F64.hull_bounds
#print axioms AlgebraicLifting.Core.F64.hull_vertices  #print axioms AlgebraicLifting.Core.F64.total_degree  #print axioms AlgebraicLifting.Core.F64.bezout_product  #print axioms AlgebraicLifting.Core.F64.mixed_area
#print axioms AlgebraicLifting.Core.F64.pullback_support  #print axioms AlgebraicLifting.Core.F64.residue_surjective  #print axioms AlgebraicLifting.Core.F64.tag_mul  #print axioms AlgebraicLifting.Core.F64.residue_mul
#print axioms AlgebraicLifting.Core.F64.residue_kernel  #print axioms AlgebraicLifting.Core.F64.solution_coeff  #print axioms AlgebraicLifting.Core.F64.sharp_sum  #print axioms AlgebraicLifting.Core.F64.sharp_sum_energy
#print axioms AlgebraicLifting.Core.F64.torus_card  #print axioms AlgebraicLifting.Core.F64.label_iff  #print axioms AlgebraicLifting.Core.F64.selector_eval  #print axioms AlgebraicLifting.Core.F64.test_iff
#print axioms AlgebraicLifting.Core.F64.encode_label  #print axioms AlgebraicLifting.Core.F64.bit_inj  #print axioms AlgebraicLifting.Core.F64.encode_inj  #print axioms AlgebraicLifting.Core.F64.fiber_card
#print axioms AlgebraicLifting.Core.F64.load_changed  #print axioms AlgebraicLifting.Core.F64.load_original  #print axioms AlgebraicLifting.Core.F64.all_count  #print axioms AlgebraicLifting.Core.F64.exact_count
#print axioms AlgebraicLifting.Core.F64.deficit  #print axioms AlgebraicLifting.Core.F64.sharp_character  #print axioms AlgebraicLifting.Core.F64.sharp_energy  #print axioms AlgebraicLifting.Core.F64.primitive
#print axioms AlgebraicLifting.Core.F64.t3  #print axioms AlgebraicLifting.Core.F64.t7  #print axioms AlgebraicLifting.Core.F64.t8  #print axioms AlgebraicLifting.Core.F64.gTrace
#print axioms AlgebraicLifting.Core.F64.invB  #print axioms AlgebraicLifting.Core.F64.coord_matrix  #print axioms AlgebraicLifting.Core.F64.param_eq  #print axioms AlgebraicLifting.Core.F64.param_coord
#print axioms AlgebraicLifting.Core.F64.param_inv  #print axioms AlgebraicLifting.Core.F64.bit_sq  #print axioms AlgebraicLifting.Core.F64.coord_eqn  #print axioms AlgebraicLifting.Core.F64.coord_ne
#print axioms AlgebraicLifting.Core.F64.coord_pow  #print axioms AlgebraicLifting.Core.F64.exists_bit  #print axioms AlgebraicLifting.Core.F64.solve  #print axioms AlgebraicLifting.Core.F64.jump
#print axioms AlgebraicLifting.Core.F64.no_jump  #print axioms AlgebraicLifting.Core.F64.Table.transition  #print axioms AlgebraicLifting.Core.F64.Table.checked  #print axioms AlgebraicLifting.Core.F64.Table.nonzero_cover
#print axioms AlgebraicLifting.Core.F64.Table.census  #print axioms AlgebraicLifting.Core.F64.correction_eval  #print axioms AlgebraicLifting.Core.F64.row_character  #print axioms AlgebraicLifting.Core.F64.solution_character
#print axioms AlgebraicLifting.Core.F64.tail_even  #print axioms AlgebraicLifting.Core.F64.tail_weight  #print axioms AlgebraicLifting.Core.F64.leading_det  #print axioms AlgebraicLifting.Core.F64.modular_bound
#print axioms AlgebraicLifting.Core.F64.attained  #print axioms AlgebraicLifting.Core.frobeniusFiber  #print axioms AlgebraicLifting.Core.logDerivative  #print axioms AlgebraicLifting.Core.pivotFamily
#print axioms AlgebraicLifting.Core.genericFamily  #print axioms AlgebraicLifting.Core.generated_trdeg_le  #print axioms AlgebraicLifting.Core.recover_row  #print axioms AlgebraicLifting.Core.generated_tower
#print axioms AlgebraicLifting.Core.genericSlice  #print axioms AlgebraicLifting.Core.value_mem_coordinates  #print axioms AlgebraicLifting.Core.degree_map_bound  #print axioms AlgebraicLifting.Core.activeBound
#print axioms AlgebraicLifting.Core.gridDegreeBound  #print axioms AlgebraicLifting.Core.freezeMap_C  #print axioms AlgebraicLifting.Core.freezeMap_X  #print axioms AlgebraicLifting.Core.freezeMap_ker_le
#print axioms AlgebraicLifting.Core.freezeMap_ker_lt  #print axioms AlgebraicLifting.Core.freezeMap_height  #print axioms AlgebraicLifting.Core.pointHeight  #print axioms AlgebraicLifting.Core.smallerPrimeThroughPoint
#print axioms AlgebraicLifting.Core.primeAvoidingParameter  #print axioms AlgebraicLifting.Core.constant_aeval  #print axioms AlgebraicLifting.Core.series_completion  #print axioms AlgebraicLifting.Core.series_increment
#print axioms AlgebraicLifting.Core.residual_increment  #print axioms AlgebraicLifting.Core.hensel_step  #print axioms AlgebraicLifting.Core.henselLift  #print axioms AlgebraicLifting.Core.boundOfPrimes
#print axioms AlgebraicLifting.Core.isolatedBezout  #print axioms AlgebraicLifting.Core.primeCoordinates_eval  #print axioms AlgebraicLifting.Core.primeCoordinates_zero_iff  #print axioms AlgebraicLifting.Core.primeCoordinates_generate
#print axioms AlgebraicLifting.Core.prime_maximal_of_algebraic  #print axioms AlgebraicLifting.Core.specialFiberPrime  #print axioms AlgebraicLifting.Core.isolatedPrime  #print axioms AlgebraicLifting.Core.Simplex.mon_X
#print axioms AlgebraicLifting.Core.Simplex.separate  #print axioms AlgebraicLifting.Core.Simplex.interpolate_independent  #print axioms AlgebraicLifting.Core.Simplex.finite  #print axioms AlgebraicLifting.Core.Simplex.ordinary
#print axioms AlgebraicLifting.Core.Simplex.boxes  #print axioms AlgebraicLifting.Core.Simplex.ordinary_limit  #print axioms AlgebraicLifting.Core.Simplex.volume  #print axioms AlgebraicLifting.Core.interpolate
#print axioms AlgebraicLifting.Core.reduceValues  #print axioms AlgebraicLifting.Core.perturbedBound  #print axioms AlgebraicLifting.Core.translatesIndependent  #print axioms AlgebraicLifting.Core.reduceParameter
#print axioms AlgebraicLifting.Core.parameterBound  #print axioms AlgebraicLifting.Core.pencil_increment  #print axioms AlgebraicLifting.Core.pencil_step  #print axioms AlgebraicLifting.Core.pencilLift
#print axioms AlgebraicLifting.Core.mapPoint  #print axioms AlgebraicLifting.Core.selectionBound  #print axioms AlgebraicLifting.Core.overdetermined  #print axioms AlgebraicLifting.Core.freeDimensionBound
#print axioms AlgebraicLifting.Core.smoothFamilyBound  #print axioms AlgebraicLifting.Core.smoothFiberBound  #print axioms AlgebraicLifting.Core.Spectrum.pull_inj  #print axioms AlgebraicLifting.Core.Spectrum.covered_sum
#print axioms AlgebraicLifting.Core.Spectrum.ambient_sum  #print axioms AlgebraicLifting.Core.Spectrum.multiSubstitution  #print axioms AlgebraicLifting.Core.translateAverage  #print axioms AlgebraicLifting.Core.character_ne
#print axioms AlgebraicLifting.Core.pullCharacter  #print axioms AlgebraicLifting.Core.modularTorusBound  #print axioms AlgebraicLifting.Core.noFiniteOrbit  #print axioms AlgebraicLifting.Core.independentParameter
#print axioms AlgebraicLifting.Core.onTerms  #print axioms AlgebraicLifting.Core.transferBound  #print axioms AlgebraicLifting.Core.windowFamilyBound  #print axioms AlgebraicLifting.Core.coverBranches
#print axioms AlgebraicLifting.Core.coverDegree  #print axioms AlgebraicLifting.Core.coverEval  #print axioms AlgebraicLifting.Core.coverJacobian  #print axioms AlgebraicLifting.Core.unroundedFamily
#print axioms AlgebraicLifting.Core.unroundedWeighted  #print axioms AlgebraicLifting.Core.Simplex.product_bound  #print axioms AlgebraicLifting.Core.Simplex.unit_bound  #print axioms AlgebraicLifting.Core.Simplex.power_bound
#print axioms AlgebraicLifting.Core.Simplex.mon_bound  #print axioms AlgebraicLifting.Core.Simplex.space_bound  #print axioms AlgebraicLifting.Core.Simplex.positive_budget  #print axioms AlgebraicLifting.Core.Simplex.compare
#print axioms AlgebraicLifting.Core.Simplex.weighted_bound  #print axioms AlgebraicLifting.Core.Simplex.weighted_count  #print axioms AlgebraicLifting.OddTensor.chooseExponent  #print axioms AlgebraicLifting.OddTensor.subexpOfCharts
#print axioms AlgebraicLifting.OddTensor.affineSubexp  #print axioms AlgebraicLifting.OddTensor.affineDensityZero  #print axioms AlgebraicLifting.OddTensor.normalizedBasis  #print axioms AlgebraicLifting.OddTensor.encoded_injective
#print axioms AlgebraicLifting.OddTensor.affine_evaluation  #print axioms AlgebraicLifting.OddTensor.rank_map_smul_le  #print axioms AlgebraicLifting.OddTensor.rank_additive_bound  #print axioms AlgebraicLifting.OddTensor.rank_sum_bound
#print axioms AlgebraicLifting.OddTensor.baseChange_degree  #print axioms AlgebraicLifting.OddTensor.encoded_rank  #print axioms AlgebraicLifting.OddTensor.basisInjection  #print axioms AlgebraicLifting.OddTensor.powerCount
#print axioms AlgebraicLifting.OddTensor.flattenLaw  #print axioms AlgebraicLifting.OddTensor.chooseColumns  #print axioms AlgebraicLifting.OddTensor.chooseMinor  #print axioms AlgebraicLifting.OddTensor.left_join
#print axioms AlgebraicLifting.OddTensor.right_join  #print axioms AlgebraicLifting.OddTensor.nullEquation  #print axioms AlgebraicLifting.OddTensor.minorsDegree  #print axioms AlgebraicLifting.OddTensor.rank_by_minors
#print axioms AlgebraicLifting.OddTensor.rank_minors_eval  #print axioms AlgebraicLifting.OddTensor.chartFree  #print axioms AlgebraicLifting.OddTensor.fixedRows  #print axioms AlgebraicLifting.OddTensor.rowBound
#print axioms AlgebraicLifting.OddTensor.exactRank  #print axioms AlgebraicLifting.OddTensor.rankBound  #print axioms AlgebraicLifting.OddTensor.tensorBound  #print axioms AlgebraicLifting.OddTensor.cyclicRank
#print axioms AlgebraicLifting.OddTensor.symmetricRank  #print axioms AlgebraicLifting.OddTensor.restrictedDiagonal_linear  #print axioms AlgebraicLifting.OddTensor.restrictedDiagonal_invariant  #print axioms AlgebraicLifting.OddTensor.restrictedDiagonal_pure
#print axioms AlgebraicLifting.OddTensor.restrictedDiagonal_row  #print axioms AlgebraicLifting.OddTensor.restrictedDiagonal_rank  #print axioms AlgebraicLifting.OddTensor.exists_intransitive_pencil  #print axioms AlgebraicLifting.OddTensor.colorTerm_linear
#print axioms AlgebraicLifting.OddTensor.colorTerm_comp  #print axioms AlgebraicLifting.OddTensor.colorTerm_mixed  #print axioms AlgebraicLifting.OddTensor.colorTerm_row  #print axioms AlgebraicLifting.OddTensor.colorTerm_zero
#print axioms AlgebraicLifting.OddTensor.remainderTerm_comp  #print axioms AlgebraicLifting.OddTensor.orbitPencil_linear  #print axioms AlgebraicLifting.OddTensor.orbitPencil_invariant  #print axioms AlgebraicLifting.OddTensor.orbitPencil_diagonal
#print axioms AlgebraicLifting.OddTensor.orbitPencil_row  #print axioms AlgebraicLifting.OddTensor.orbitPencil_off  #print axioms AlgebraicLifting.OddTensor.orbitPencil_rank  #print axioms AlgebraicLifting.OddTensor.detDegree
#print axioms AlgebraicLifting.OddTensor.equationsDegree  #print axioms AlgebraicLifting.OddTensor.evalEquations  #print axioms AlgebraicLifting.OddTensor.jacobian  #print axioms AlgebraicLifting.OddTensor.chartBound
#print axioms AlgebraicLifting.OddTensor.twoColumns  #print axioms AlgebraicLifting.OddTensor.averageSymm  #print axioms AlgebraicLifting.OddTensor.averageLinear  #print axioms AlgebraicLifting.OddTensor.averageDiag
#print axioms AlgebraicLifting.OddTensor.averageRank  #print axioms AlgebraicLifting.OddTensor.hermitianRank  #print axioms AlgebraicLifting.OddTensor.hermitianDiag  #print axioms AlgebraicLifting.OddTensor.hermitianStar
#print axioms AlgebraicLifting.OddTensor.tangent  #print axioms AlgebraicLifting.OddTensor.moving  #print axioms AlgebraicLifting.OddTensor.degreeSubst  #print axioms AlgebraicLifting.OddTensor.evalSubst
#print axioms AlgebraicLifting.OddTensor.fixedMenu  #print axioms AlgebraicLifting.OddTensor.fixedChart  #print axioms AlgebraicLifting.OddTensor.countBy  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.regular_apply
#print axioms AlgebraicLifting.OddTensor.GroupAlgebra.augmentation_apply  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.term_invariant  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.surviving_term  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.regular_det
#print axioms AlgebraicLifting.OddTensor.GroupAlgebra.regular_rank  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.orbit_sum  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.wreath_apply  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.wreath_injective
#print axioms AlgebraicLifting.OddTensor.GroupAlgebra.conjugate_apply  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.wreath_range  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.prime_power_identity  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.sign_translation
#print axioms AlgebraicLifting.OddTensor.GroupAlgebra.sign_wreath  #print axioms AlgebraicLifting.OddTensor.diagonalTensor_pure  #print axioms AlgebraicLifting.OddTensor.diagonalTensor_invariant  #print axioms AlgebraicLifting.OddTensor.diagonalTensor_linear
#print axioms AlgebraicLifting.OddTensor.diagonalTensor_eval  #print axioms AlgebraicLifting.OddTensor.diagonalTensor_rank  #print axioms AlgebraicLifting.OddTensor.card_nonzero  #print axioms AlgebraicLifting.OddTensor.support_fiber_card
#print axioms AlgebraicLifting.OddTensor.hamming_shell  #print axioms AlgebraicLifting.OddTensor.diagonalTensor_count  #print axioms AlgebraicLifting.OddTensor.diagonalPencil_count  #print axioms AlgebraicLifting.OddTensor.hamming_one
#print axioms AlgebraicLifting.OddTensor.diagonalPencil_rank_one_count  #print axioms AlgebraicLifting.OddTensor.Lift.two_ne  #print axioms AlgebraicLifting.OddTensor.Lift.derivative_iff_expand  #print axioms AlgebraicLifting.OddTensor.Lift.universal_iff_expand
#print axioms AlgebraicLifting.OddTensor.Lift.stationary_universal  #print axioms AlgebraicLifting.OddTensor.Lift.vanishing_iff_dvd  #print axioms AlgebraicLifting.OddTensor.Lift.stationary_iff_normal  #print axioms AlgebraicLifting.OddTensor.Lift.det_add_entry
#print axioms AlgebraicLifting.OddTensor.Lift.symmetric_restrict  #print axioms AlgebraicLifting.OddTensor.Lift.symmetric_one  #print axioms AlgebraicLifting.OddTensor.Lift.symmetric_two  #print axioms AlgebraicLifting.OddTensor.Lift.symmetric_iff
#print axioms AlgebraicLifting.OddTensor.Lift.full_iff  #print axioms AlgebraicLifting.OddTensor.Lift.full_iff_normal  #print axioms AlgebraicLifting.OddTensor.Lift.symmetric_iff_normal  #print axioms AlgebraicLifting.OddTensor.Lift.derivative_iff_power
#print axioms AlgebraicLifting.OddTensor.Lift.universal_iff_power  #print axioms AlgebraicLifting.OddTensor.Lift.image_iff_columns  #print axioms AlgebraicLifting.OddTensor.Lift.rotate_sum  #print axioms AlgebraicLifting.OddTensor.Lift.wedge_congruence
#print axioms AlgebraicLifting.OddTensor.Lift.ImageCondition.transform  #print axioms AlgebraicLifting.OddTensor.Lift.image_congruence_iff  #print axioms AlgebraicLifting.OddTensor.Lift.image_diagonal_iff  #print axioms AlgebraicLifting.OddTensor.Lift.diagonalize
#print axioms AlgebraicLifting.OddTensor.Lift.sym_isSymm  #print axioms AlgebraicLifting.OddTensor.Lift.skew_isSkew  #print axioms AlgebraicLifting.OddTensor.Lift.field_two_ne  #print axioms AlgebraicLifting.OddTensor.Lift.sym_add_skew
#print axioms AlgebraicLifting.OddTensor.Lift.jet_fst  #print axioms AlgebraicLifting.OddTensor.Lift.jet_snd  #print axioms AlgebraicLifting.OddTensor.Lift.jet_two  #print axioms AlgebraicLifting.OddTensor.Lift.jet_minor
#print axioms AlgebraicLifting.OddTensor.Lift.directional_det  #print axioms AlgebraicLifting.OddTensor.Lift.background_skew  #print axioms AlgebraicLifting.OddTensor.Lift.even_sufficient  #print axioms AlgebraicLifting.OddTensor.Lift.odd_sufficient
#print axioms AlgebraicLifting.OddTensor.Lift.shear_plane  #print axioms AlgebraicLifting.OddTensor.Lift.shared_minor  #print axioms AlgebraicLifting.OddTensor.Lift.swap_rows  #print axioms AlgebraicLifting.OddTensor.Lift.swap_columns
#print axioms AlgebraicLifting.OddTensor.Lift.plucker  #print axioms AlgebraicLifting.OddTensor.Lift.plucker_pivot  #print axioms AlgebraicLifting.OddTensor.Lift.sheared_pivot  #print axioms AlgebraicLifting.OddTensor.Lift.forbidden_pair
#print axioms AlgebraicLifting.OddTensor.Lift.even_minors  #print axioms AlgebraicLifting.OddTensor.Lift.alternating_even_iff  #print axioms AlgebraicLifting.OddTensor.Lift.det_pair  #print axioms AlgebraicLifting.OddTensor.Lift.select_det
#print axioms AlgebraicLifting.OddTensor.Lift.det_sum_select  #print axioms AlgebraicLifting.OddTensor.Lift.select_neg  #print axioms AlgebraicLifting.OddTensor.Lift.det_even_part  #print axioms AlgebraicLifting.OddTensor.Lift.skew_pair
#print axioms AlgebraicLifting.OddTensor.Lift.wedgeValue_degenerate  #print axioms AlgebraicLifting.OddTensor.Lift.wedgeForm_basis  #print axioms AlgebraicLifting.OddTensor.Lift.wedgeForm_zero  #print axioms AlgebraicLifting.OddTensor.Lift.alternating_odd_exterior
#print axioms AlgebraicLifting.OddTensor.Lift.wedge_rotate  #print axioms AlgebraicLifting.OddTensor.Lift.wedge_pivot  #print axioms AlgebraicLifting.OddTensor.Lift.wedge_shear  #print axioms AlgebraicLifting.OddTensor.Lift.odd_columns
#print axioms AlgebraicLifting.OddTensor.Lift.alternating_odd_iff  #print axioms AlgebraicLifting.OddTensor.Lift.rational_two_ne  #print axioms AlgebraicLifting.OddTensor.Lift.wedge_iff_image  #print axioms AlgebraicLifting.OddTensor.Lift.skew_direction
#print axioms AlgebraicLifting.OddTensor.Lift.wedge_iff_diagonal  #print axioms AlgebraicLifting.OddTensor.Lift.alternating_odd_image  #print axioms AlgebraicLifting.OddTensor.Lift.alternating_odd_diagonal  #print axioms AlgebraicLifting.OddTensor.Lift.perturb_det
#print axioms AlgebraicLifting.OddTensor.Lift.alternating_perturb  #print axioms AlgebraicLifting.OddTensor.Lift.universal_skip  #print axioms AlgebraicLifting.OddTensor.Lift.alternating_permute  #print axioms AlgebraicLifting.OddTensor.Lift.alternating_restrict
#print axioms AlgebraicLifting.OddTensor.Lift.admissible_split  #print axioms AlgebraicLifting.OddTensor.Lift.skew_diag  #print axioms AlgebraicLifting.OddTensor.Lift.alternating_congruence  #print axioms AlgebraicLifting.OddTensor.Lift.shear_map
#print axioms AlgebraicLifting.OddTensor.Lift.Admissible.shear_test  #print axioms AlgebraicLifting.OddTensor.Lift.shear_fixed  #print axioms AlgebraicLifting.OddTensor.Lift.shear_row  #print axioms AlgebraicLifting.OddTensor.Lift.shear_col
#print axioms AlgebraicLifting.OddTensor.Lift.shear_diag  #print axioms AlgebraicLifting.OddTensor.Lift.odd_diagonal  #print axioms AlgebraicLifting.OddTensor.Lift.odd_stationary  #print axioms AlgebraicLifting.OddTensor.Lift.plane_identity
#print axioms AlgebraicLifting.OddTensor.Lift.even_stationary  #print axioms AlgebraicLifting.OddTensor.Lift.plane_minor  #print axioms AlgebraicLifting.OddTensor.Lift.triple_formula  #print axioms AlgebraicLifting.OddTensor.Lift.triple_wedge
#print axioms AlgebraicLifting.OddTensor.Lift.alternating_diag  #print axioms AlgebraicLifting.OddTensor.Lift.odd_lift_formula  #print axioms AlgebraicLifting.OddTensor.Lift.odd_witness  #print axioms AlgebraicLifting.OddTensor.Lift.even_lift_formula
#print axioms AlgebraicLifting.OddTensor.Lift.even_witness  #print axioms AlgebraicLifting.OddTensor.law_extension  #print axioms AlgebraicLifting.OddTensor.subexponential  #print axioms AlgebraicLifting.OddTensor.affinePower
#print axioms AlgebraicLifting.OddTensor.rowCost_sum_bound  #print axioms AlgebraicLifting.OddTensor.chartAlternative  #print axioms AlgebraicLifting.OddTensor.mergedFiber  #print axioms AlgebraicLifting.OddTensor.mergedExact
#print axioms AlgebraicLifting.OddTensor.mergedBound  #print axioms AlgebraicLifting.OddTensor.lucas_nonvanishing  #print axioms AlgebraicLifting.OddTensor.choose_not_dvd_iff  #print axioms AlgebraicLifting.OddTensor.residue_sum
#print axioms AlgebraicLifting.OddTensor.multinomial_not_dvd_iff  #print axioms AlgebraicLifting.OddTensor.noCarry_iff_digits  #print axioms AlgebraicLifting.OddTensor.multinomial_not_dvd_iff_digits  #print axioms AlgebraicLifting.OddTensor.histogram_sum
#print axioms AlgebraicLifting.OddTensor.wordClass_card  #print axioms AlgebraicLifting.OddTensor.symmetric_orbit_not_dvd_iff  #print axioms AlgebraicLifting.OddTensor.orbitDiag  #print axioms AlgebraicLifting.OddTensor.shift_iterate
#print axioms AlgebraicLifting.OddTensor.mixed_divisible  #print axioms AlgebraicLifting.OddTensor.cyclicPowerDiag  #print axioms AlgebraicLifting.OddTensor.cyclicDiag  #print axioms AlgebraicLifting.OddTensor.class_perm
#print axioms AlgebraicLifting.OddTensor.multinomial_dvd  #print axioms AlgebraicLifting.OddTensor.symmetricSupportDiag  #print axioms AlgebraicLifting.OddTensor.symmetricDiag  #print axioms AlgebraicLifting.OddTensor.rank_one_description
#print axioms AlgebraicLifting.OddTensor.rank_one_line  #print axioms AlgebraicLifting.OddTensor.rank_one_bound  #print axioms AlgebraicLifting.OddTensor.rank_one_count  #print axioms AlgebraicLifting.OddTensor.independent_before_frobenius
#print axioms AlgebraicLifting.OddTensor.homogeneous_eval_sum  #print axioms AlgebraicLifting.OddTensor.coefficient_minors  #print axioms AlgebraicLifting.OddTensor.tensor_tail_minors  #print axioms AlgebraicLifting.OddTensor.line_of_proportional_tails
#print axioms AlgebraicLifting.OddTensor.tailSpan  #print axioms AlgebraicLifting.OddTensor.basisOfMinor  #print axioms AlgebraicLifting.OddTensor.chooseRows  #print axioms AlgebraicLifting.OddTensor.minorOnRows
#print axioms AlgebraicLifting.OddTensor.constantUnique  #print axioms AlgebraicLifting.OddTensor.restrictedBasis  #print axioms AlgebraicLifting.OddTensor.reducedExactRank  #print axioms AlgebraicLifting.OddTensor.reducedStrata
#print axioms AlgebraicLifting.OddTensor.wordOrbit_comp  #print axioms AlgebraicLifting.OddTensor.comp_mem_wordOrbit_iff  #print axioms AlgebraicLifting.OddTensor.mixedClass_eq_wordOrbit  #print axioms AlgebraicLifting.OddTensor.sylowDiag
#print axioms AlgebraicLifting.OddTensor.cancellation_iff_mixed  #print axioms AlgebraicLifting.OddTensor.cancellation_iff_power  #print axioms AlgebraicLifting.OddTensor.mem_wordOrbit  #print axioms AlgebraicLifting.OddTensor.wordOrbit_eq_iff
#print axioms AlgebraicLifting.OddTensor.pure_of_mem_wordOrbit  #print axioms AlgebraicLifting.OddTensor.sylow_transitive_iff_power  #print axioms AlgebraicLifting.OddTensor.mixed_of_sylow  #print axioms AlgebraicLifting.OddTensor.sylow_of_mixed
#print axioms AlgebraicLifting.OddTensor.mixed_iff_sylow  #print axioms AlgebraicLifting.OddTensor.mixed_iff_some_sylow  #print axioms AlgebraicLifting.OddTensor.mixed_iff_power  #print axioms AlgebraicLifting.OddTensor.mixed_iff_all_alphabets
#print axioms AlgebraicLifting.OddTensor.embeddings_separated  #print axioms AlgebraicLifting.OddTensor.eval_under_embedding  #print axioms AlgebraicLifting.OddTensor.algebraic_of_power_equations  #print axioms AlgebraicLifting.OddTensor.trdeg_of_algebraic_adjoin
#print axioms AlgebraicLifting.OddTensor.algebraicAtMinor  #print axioms AlgebraicLifting.OddTensor.trdeg_of_diagLaw  #print axioms AlgebraicLifting.OddTensor.trdeg_of_mixed  #print axioms AlgebraicLifting.OddTensor.trdeg_rank_one
#print axioms AlgebraicLifting.OddTensor.generic_plane  #print axioms AlgebraicLifting.OddTensor.failure_of_coordinate_plane  #print axioms AlgebraicLifting.OddTensor.rank_one_failure  #print axioms AlgebraicLifting.OddTensor.rank_one_rigidity
#print axioms AlgebraicLifting.OddTensor.rank_one_iff_transitive  #print axioms AlgebraicLifting.OddTensor.bad_orbit_plane  #print axioms AlgebraicLifting.OddTensor.rigidity_of_mixed  #print axioms AlgebraicLifting.OddTensor.rank_rigidity_iff_mixed
#print axioms AlgebraicLifting.OddTensor.rank_rigidity_iff_sylow  #print axioms AlgebraicLifting.OddTensor.all_ranks_iff_power  #print axioms AlgebraicLifting.OddTensor.rank_rigidity_iff_cancellation  #print axioms AlgebraicLifting.OddTensor.symmetryOfTransitive
#print axioms AlgebraicLifting.OddTensor.constantFiber  #print axioms AlgebraicLifting.OddTensor.sylowGeometricLaw  #print axioms AlgebraicLifting.OddTensor.sylowDegree  #print axioms AlgebraicLifting.OddTensor.sylowGrid
#print axioms AlgebraicLifting.OddTensor.sylowPower  #print axioms AlgebraicLifting.OddTensor.slotFormula  #print axioms AlgebraicLifting.OddTensor.pureOfRankOne  #print axioms AlgebraicLifting.CharTwo.Directed.Model.H.congr_simp
#print axioms AlgebraicLifting.CharTwo.Directed.Model.H.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Model.Q.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Model.allowed.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Model.code.congr_simp
#print axioms AlgebraicLifting.CharTwo.Directed.Model.code.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Model.low  #print axioms AlgebraicLifting.CharTwo.Directed.Model.mask.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Model.mk.congr_simp
#print axioms AlgebraicLifting.CharTwo.Directed.Model.mk.inj  #print axioms AlgebraicLifting.CharTwo.Directed.Model.mk.injEq  #print axioms AlgebraicLifting.CharTwo.Directed.Model.mk.sizeOf_spec  #print axioms AlgebraicLifting.CharTwo.Directed.Model.run.congr_simp
#print axioms AlgebraicLifting.CharTwo.Directed.Model.scale.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Model.sizeBound.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Model.total.congr_simp  #print axioms AlgebraicLifting.CharTwo.Directed.Model.total.eq_1
#print axioms AlgebraicLifting.CharTwo.Directed.Model.u.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Net.coef.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Net.flag  #print axioms AlgebraicLifting.CharTwo.Directed.Net.mk.congr_simp
#print axioms AlgebraicLifting.CharTwo.Directed.Net.mk.inj  #print axioms AlgebraicLifting.CharTwo.Directed.Net.mk.injEq  #print axioms AlgebraicLifting.CharTwo.Directed.Net.mk.sizeOf_spec  #print axioms AlgebraicLifting.CharTwo.Directed.Net.model.eq_1
#print axioms AlgebraicLifting.CharTwo.Directed.Net.reduced.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Net.row.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Net.solve.congr_simp  #print axioms AlgebraicLifting.CharTwo.Directed.Net.solve.eq_1
#print axioms AlgebraicLifting.CharTwo.Directed.Net.split.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Net.sqpart.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Net.support.eq_1  #print axioms AlgebraicLifting.CharTwo.Directed.Net.symp
#print axioms AlgebraicLifting.CharTwo.Frequency.Blocks.hi  #print axioms AlgebraicLifting.CharTwo.Frequency.Blocks.hj  #print axioms AlgebraicLifting.CharTwo.Frequency.Blocks.mk.inj  #print axioms AlgebraicLifting.CharTwo.Frequency.Blocks.mk.injEq
#print axioms AlgebraicLifting.CharTwo.Frequency.Blocks.mk.sizeOf_spec  #print axioms AlgebraicLifting.CharTwo.Frequency.Blocks.model.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Chart.equations.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Layout.X.eq_1
#print axioms AlgebraicLifting.CharTwo.Frequency.Layout.mk.inj  #print axioms AlgebraicLifting.CharTwo.Frequency.Layout.mk.injEq  #print axioms AlgebraicLifting.CharTwo.Frequency.Layout.mk.sizeOf_spec  #print axioms AlgebraicLifting.CharTwo.Frequency.Layout.off
#print axioms AlgebraicLifting.CharTwo.Frequency.Layout.on  #print axioms AlgebraicLifting.CharTwo.Frequency.Layout.pack.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.back.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.cost.eq_1
#print axioms AlgebraicLifting.CharTwo.Frequency.Model.extend0.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.front.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.fx.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.good.eq_1
#print axioms AlgebraicLifting.CharTwo.Frequency.Model.gy.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.mk.inj  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.mk.injEq  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.mk.sizeOf_spec
#print axioms AlgebraicLifting.CharTwo.Frequency.Model.rhs.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.term.congr_simp  #print axioms AlgebraicLifting.CharTwo.Frequency.Model.term.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.C.eq_1
#print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.D.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.M.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.block.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.border.eq_1
#print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.column.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.column.eq_2  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.column.eq_3  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.coord.eq_1
#print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.count.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.idx.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.mk.inj  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.mk.injEq
#print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.mk.sizeOf_spec  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.polyBlock.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.Pencil.system.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.bil.congr_simp
#print axioms AlgebraicLifting.CharTwo.Frequency.bil.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.coef.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.gated.congr_simp  #print axioms AlgebraicLifting.CharTwo.Frequency.gated.eq_1
#print axioms AlgebraicLifting.CharTwo.Frequency.liftF.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.mask.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.mat.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.output.eq_1
#print axioms AlgebraicLifting.CharTwo.Frequency.phase.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.sqpart.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.tangent.eq_1  #print axioms AlgebraicLifting.CharTwo.Frequency.value.eq_1
#print axioms AlgebraicLifting.CharTwo.Frequency.χ.congr_simp  #print axioms AlgebraicLifting.CharTwo.Frequency.χ.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.A.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.Data.Satisfies.eq_1
#print axioms AlgebraicLifting.CharTwo.Graph.Data.contribution.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.Data.extendZero.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.Data.left.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.Data.mk.inj
#print axioms AlgebraicLifting.CharTwo.Graph.Data.mk.injEq  #print axioms AlgebraicLifting.CharTwo.Graph.Data.mk.sizeOf_spec  #print axioms AlgebraicLifting.CharTwo.Graph.Data.reciprocity  #print axioms AlgebraicLifting.CharTwo.Graph.Data.right.eq_1
#print axioms AlgebraicLifting.CharTwo.Graph.Data.symp  #print axioms AlgebraicLifting.CharTwo.Graph.J.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.bordered.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.flipV.eq_1
#print axioms AlgebraicLifting.CharTwo.Graph.mix.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.pair.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.prolong.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.quadric.eq_1
#print axioms AlgebraicLifting.CharTwo.Graph.row.eq_1  #print axioms AlgebraicLifting.CharTwo.Graph.vecMap.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.correction.congr_simp  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.correction.eq_1
#print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.genericMatrix.congr_simp  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.genericMatrix.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.grid.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.lifted.eq_1
#print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.linear.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.rootDiag.congr_simp  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.rows.congr_simp  #print axioms AlgebraicLifting.CharTwo.Transfer.EvenQ.rows.eq_1
#print axioms AlgebraicLifting.CharTwo.Transfer.Family.Covered.congr_simp  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.deg  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.diag  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.freeze.eq_1
#print axioms AlgebraicLifting.CharTwo.Transfer.Family.mk.inj  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.mk.injEq  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.mk.sizeOf_spec  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.pivot.congr_simp
#print axioms AlgebraicLifting.CharTwo.Transfer.Family.symm  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.val.congr_simp  #print axioms AlgebraicLifting.CharTwo.Transfer.Family.val.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.Satisfies.eq_1
#print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.iso  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.mk.inj  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.mk.injEq  #print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.System.mk.sizeOf_spec
#print axioms AlgebraicLifting.CharTwo.Transfer.Restricted.pairing.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.Selection.correction.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.Selection.defect.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.Selection.upper.eq_1
#print axioms AlgebraicLifting.CharTwo.Transfer.generic.congr_simp  #print axioms AlgebraicLifting.CharTwo.Transfer.generic.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.liftB.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.pencil.eq_1
#print axioms AlgebraicLifting.CharTwo.Transfer.poly.eq_1  #print axioms AlgebraicLifting.CharTwo.Transfer.schur.eq_1  #print axioms AlgebraicLifting.Core.Equality.R.congr_simp  #print axioms AlgebraicLifting.Core.Equality.R.eq_1
#print axioms AlgebraicLifting.Core.Equality.affine.eq_1  #print axioms AlgebraicLifting.Core.Equality.c.congr_simp  #print axioms AlgebraicLifting.Core.Equality.c.eq_1  #print axioms AlgebraicLifting.Core.Equality.coefficient.congr_simp
#print axioms AlgebraicLifting.Core.Equality.coefficient.eq_1  #print axioms AlgebraicLifting.Core.Equality.dilation.congr_simp  #print axioms AlgebraicLifting.Core.Equality.dilation.eq_1  #print axioms AlgebraicLifting.Core.Equality.entry.eq_1
#print axioms AlgebraicLifting.Core.Equality.entry.eq_2  #print axioms AlgebraicLifting.Core.Equality.folded.eq_1  #print axioms AlgebraicLifting.Core.Equality.folded.eq_2  #print axioms AlgebraicLifting.Core.Equality.frequency.eq_1
#print axioms AlgebraicLifting.Core.Equality.labels.eq_1  #print axioms AlgebraicLifting.Core.Equality.normalized.eq_1  #print axioms AlgebraicLifting.Core.Equality.offset.congr_simp  #print axioms AlgebraicLifting.Core.Equality.offset.eq_1
#print axioms AlgebraicLifting.Core.Equality.offset.eq_2  #print axioms AlgebraicLifting.Core.Equality.residual.congr_simp  #print axioms AlgebraicLifting.Core.Equality.residual.eq_1  #print axioms AlgebraicLifting.Core.Equality.step.eq_1
#print axioms AlgebraicLifting.Core.Equality.support.congr_simp  #print axioms AlgebraicLifting.Core.Equality.support.eq_1  #print axioms AlgebraicLifting.Core.Equality.weight.eq_1  #print axioms AlgebraicLifting.Core.Equality.zeros.congr_simp
#print axioms AlgebraicLifting.Core.F64.B.eq_1  #print axioms AlgebraicLifting.Core.F64.Table.accept.eq_1  #print axioms AlgebraicLifting.Core.F64.Table.cell.eq_1  #print axioms AlgebraicLifting.Core.F64.Table.decode.eq_1
#print axioms AlgebraicLifting.Core.F64.Table.line.eq_1  #print axioms AlgebraicLifting.Core.F64.Table.residual.eq_1  #print axioms AlgebraicLifting.Core.F64.Table.root.eq_1  #print axioms AlgebraicLifting.Core.F64.Table.shift.eq_1
#print axioms AlgebraicLifting.Core.F64.Table.square.eq_1  #print axioms AlgebraicLifting.Core.F64.Table.word.eq_1  #print axioms AlgebraicLifting.Core.F64.bit.eq_1  #print axioms AlgebraicLifting.Core.F64.coeff.eq_1
#print axioms AlgebraicLifting.Core.F64.coord.eq_1  #print axioms AlgebraicLifting.Core.F64.corner.eq_1  #print axioms AlgebraicLifting.Core.F64.correction.eq_1  #print axioms AlgebraicLifting.Core.F64.cross₁.eq_1
#print axioms AlgebraicLifting.Core.F64.cross₂.eq_1  #print axioms AlgebraicLifting.Core.F64.cubic.eq_1  #print axioms AlgebraicLifting.Core.F64.dft.eq_1  #print axioms AlgebraicLifting.Core.F64.eqn.eq_1
#print axioms AlgebraicLifting.Core.F64.ex.eq_1  #print axioms AlgebraicLifting.Core.F64.ex.eq_2  #print axioms AlgebraicLifting.Core.F64.exponent.eq_1  #print axioms AlgebraicLifting.Core.F64.ey.eq_1
#print axioms AlgebraicLifting.Core.F64.ey.eq_2  #print axioms AlgebraicLifting.Core.F64.first.eq_1  #print axioms AlgebraicLifting.Core.F64.folded.eq_1  #print axioms AlgebraicLifting.Core.F64.g.eq_1
#print axioms AlgebraicLifting.Core.F64.geom.eq_1  #print axioms AlgebraicLifting.Core.F64.instCharPKOfNatNat  #print axioms AlgebraicLifting.Core.F64.instFactIrreduciblePolynomialZModOfNatNatModulus  #print axioms AlgebraicLifting.Core.F64.instNeZeroNatNatDegreeZModOfNatModulus
#print axioms AlgebraicLifting.Core.F64.leading.eq_1  #print axioms AlgebraicLifting.Core.F64.load.eq_1  #print axioms AlgebraicLifting.Core.F64.lower.eq_1  #print axioms AlgebraicLifting.Core.F64.mixedVolume.eq_1
#print axioms AlgebraicLifting.Core.F64.newton.eq_1  #print axioms AlgebraicLifting.Core.F64.pentagon.eq_1  #print axioms AlgebraicLifting.Core.F64.poly.eq_1  #print axioms AlgebraicLifting.Core.F64.power.eq_1
#print axioms AlgebraicLifting.Core.F64.residue.eq_1  #print axioms AlgebraicLifting.Core.F64.row.eq_1  #print axioms AlgebraicLifting.Core.F64.r₀.eq_1  #print axioms AlgebraicLifting.Core.F64.scale.eq_1
#print axioms AlgebraicLifting.Core.F64.selector.eq_1  #print axioms AlgebraicLifting.Core.F64.square.eq_1  #print axioms AlgebraicLifting.Core.F64.t.eq_1  #print axioms AlgebraicLifting.Core.F64.tag.eq_1
#print axioms AlgebraicLifting.Core.F64.tailValue.eq_1  #print axioms AlgebraicLifting.Core.F64.tailX.eq_1  #print axioms AlgebraicLifting.Core.F64.tailY.eq_1  #print axioms AlgebraicLifting.Core.F64.test.eq_1
#print axioms AlgebraicLifting.Core.F64.value.eq_1  #print axioms AlgebraicLifting.Core.F64.value.eq_2  #print axioms AlgebraicLifting.Core.F64.ω.eq_1  #print axioms AlgebraicLifting.Core.Simplex.count.eq_1
#print axioms AlgebraicLifting.Core.Simplex.mon.eq_1  #print axioms AlgebraicLifting.Core.Spectrum.coeff.eq_1  #print axioms AlgebraicLifting.Core.Spectrum.covered.eq_1  #print axioms AlgebraicLifting.Core.Spectrum.deficit.eq_1
#print axioms AlgebraicLifting.Core.Spectrum.energy.eq_1  #print axioms AlgebraicLifting.Core.Spectrum.load.eq_1  #print axioms AlgebraicLifting.Core.TranslateBounds.bound  #print axioms AlgebraicLifting.Core.TranslateBounds.cap
#print axioms AlgebraicLifting.Core.TranslateBounds.congr_simp  #print axioms AlgebraicLifting.Core.TranslateBounds.deficit  #print axioms AlgebraicLifting.Core.TranslateBounds.rigid  #print axioms AlgebraicLifting.Core.additiveSystem.eq_1
#print axioms AlgebraicLifting.Core.characterValue.eq_1  #print axioms AlgebraicLifting.Core.freezeFirst.eq_1  #print axioms AlgebraicLifting.Core.freezeMap.eq_1  #print axioms AlgebraicLifting.Core.hits.eq_1
#print axioms AlgebraicLifting.Core.pivotSystem.eq_1  #print axioms AlgebraicLifting.Core.primeCoordinates.congr_simp  #print axioms AlgebraicLifting.Core.pullPower.eq_1  #print axioms AlgebraicLifting.Core.secondWeight.eq_1
#print axioms AlgebraicLifting.Core.term.eq_1  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.augmentation.eq_1  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.conjugate.eq_1  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.regular.eq_1
#print axioms AlgebraicLifting.OddTensor.GroupAlgebra.term.congr_simp  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.term.eq_1  #print axioms AlgebraicLifting.OddTensor.GroupAlgebra.wreath.eq_1  #print axioms AlgebraicLifting.OddTensor.Lift.Admissible.skew
#print axioms AlgebraicLifting.OddTensor.Lift.Admissible.symm  #print axioms AlgebraicLifting.OddTensor.Lift.Admissible.test  #print axioms AlgebraicLifting.OddTensor.Lift.Alternating.congr_simp  #print axioms AlgebraicLifting.OddTensor.Lift.ImageCondition.eq_1
#print axioms AlgebraicLifting.OddTensor.Lift.evenLift.eq_1  #print axioms AlgebraicLifting.OddTensor.Lift.minor.eq_1  #print axioms AlgebraicLifting.OddTensor.Lift.oddLift.eq_1  #print axioms AlgebraicLifting.OddTensor.Lift.oddSample.eq_1
#print axioms AlgebraicLifting.OddTensor.Lift.perturb.eq_1  #print axioms AlgebraicLifting.OddTensor.Lift.rational.eq_1  #print axioms AlgebraicLifting.OddTensor.Lift.select.congr_simp  #print axioms AlgebraicLifting.OddTensor.Lift.select.eq_1
#print axioms AlgebraicLifting.OddTensor.Lift.shear.eq_1  #print axioms AlgebraicLifting.OddTensor.Lift.skew.eq_1  #print axioms AlgebraicLifting.OddTensor.Lift.skip.eq_1  #print axioms AlgebraicLifting.OddTensor.Lift.sym.eq_1
#print axioms AlgebraicLifting.OddTensor.Lift.wedge.eq_1  #print axioms AlgebraicLifting.OddTensor.Lift.wedgeForm.congr_simp  #print axioms AlgebraicLifting.OddTensor.Lift.wedgeValue.eq_1  #print axioms AlgebraicLifting.OddTensor.NoCarry.eq_1
#print axioms AlgebraicLifting.OddTensor.Pure.eq_1  #print axioms AlgebraicLifting.OddTensor.average.eq_1  #print axioms AlgebraicLifting.OddTensor.colorTerm.eq_1  #print axioms AlgebraicLifting.OddTensor.diagonalTensor.eq_1
#print axioms AlgebraicLifting.OddTensor.encoded.eq_1  #print axioms AlgebraicLifting.OddTensor.equationsP.eq_1  #print axioms AlgebraicLifting.OddTensor.evalDiag.eq_1  #print axioms AlgebraicLifting.OddTensor.flat.eq_1
#print axioms AlgebraicLifting.OddTensor.hamming.eq_1  #print axioms AlgebraicLifting.OddTensor.herm.eq_1  #print axioms AlgebraicLifting.OddTensor.histogram.eq_1  #print axioms AlgebraicLifting.OddTensor.joinVec.congr_simp
#print axioms AlgebraicLifting.OddTensor.joinVec.eq_1  #print axioms AlgebraicLifting.OddTensor.lowFinite  #print axioms AlgebraicLifting.OddTensor.minors.eq_1  #print axioms AlgebraicLifting.OddTensor.mixedClass.eq_1
#print axioms AlgebraicLifting.OddTensor.orbitCorrection.eq_1  #print axioms AlgebraicLifting.OddTensor.orbitPencil.eq_1  #print axioms AlgebraicLifting.OddTensor.remainderTerm.eq_1  #print axioms AlgebraicLifting.OddTensor.restrictedDiagonal.eq_1
#print axioms AlgebraicLifting.OddTensor.shift.congr_simp  #print axioms AlgebraicLifting.OddTensor.shift.eq_1  #print axioms AlgebraicLifting.OddTensor.supportSet.congr_simp  #print axioms AlgebraicLifting.OddTensor.supportSet.eq_1
#print axioms AlgebraicLifting.OddTensor.wordOrbit.eq_1
