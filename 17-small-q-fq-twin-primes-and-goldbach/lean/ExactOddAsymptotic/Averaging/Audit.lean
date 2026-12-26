import ExactOddAsymptotic.Averaging.Accounting
import ExactOddAsymptotic.Averaging.Analytic
import ExactOddAsymptotic.Averaging.CosetSpan
import ExactOddAsymptotic.Averaging.Incidence
import ExactOddAsymptotic.Averaging.Ledger
import ExactOddAsymptotic.Averaging.Pencil
import ExactOddAsymptotic.Averaging.Projection
import ExactOddAsymptotic.Averaging.Reduction
import ExactOddAsymptotic.Averaging.Shared
import ExactOddAsymptotic.Averaging.Windows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Averaging.Audit

#print axioms ExactOddAsymptotic.Averaging.Accounting.restore
#print axioms ExactOddAsymptotic.Averaging.Accounting.lowTransfer
#print axioms ExactOddAsymptotic.Averaging.Accounting.cube
#print axioms ExactOddAsymptotic.Averaging.Accounting.bilinear
#print axioms ExactOddAsymptotic.Averaging.Accounting.low
#print axioms ExactOddAsymptotic.Averaging.Analytic.monics
#print axioms ExactOddAsymptotic.Averaging.Analytic.factor
#print axioms ExactOddAsymptotic.Averaging.Analytic.smooth
#print axioms ExactOddAsymptotic.Averaging.Analytic.rough
#print axioms ExactOddAsymptotic.Averaging.Analytic.sameTop
#print axioms ExactOddAsymptotic.Averaging.Analytic.exactClass
#print axioms ExactOddAsymptotic.Averaging.Analytic.SmoothInput
#print axioms ExactOddAsymptotic.Averaging.Analytic.HayesInput
#print axioms ExactOddAsymptotic.Averaging.Analytic.WeilInput
#print axioms ExactOddAsymptotic.Averaging.Analytic.mobius
#print axioms ExactOddAsymptotic.Averaging.Analytic.SawinInput
#print axioms ExactOddAsymptotic.Averaging.Analytic.marked
#print axioms ExactOddAsymptotic.Averaging.Analytic.MarkedInput
#print axioms ExactOddAsymptotic.Averaging.CosetSpan.LiftTest
#print axioms ExactOddAsymptotic.Averaging.CosetSpan.FillTest
#print axioms ExactOddAsymptotic.Averaging.CosetSpan.fourFactors
#print axioms ExactOddAsymptotic.Averaging.CosetSpan.separateShifts
#print axioms ExactOddAsymptotic.Averaging.CosetSpan.slack
#print axioms ExactOddAsymptotic.Averaging.CosetSpan.lastDegree
#print axioms ExactOddAsymptotic.Averaging.CosetSpan.polarized
#print axioms ExactOddAsymptotic.Averaging.Incidence.gram
#print axioms ExactOddAsymptotic.Averaging.Incidence.afterCauchy
#print axioms ExactOddAsymptotic.Averaging.Incidence.aligned
#print axioms ExactOddAsymptotic.Averaging.Incidence.complementaryCounts
#print axioms ExactOddAsymptotic.Averaging.Incidence.oneBit
#print axioms ExactOddAsymptotic.Averaging.Ledger.below
#print axioms ExactOddAsymptotic.Averaging.Ledger.above
#print axioms ExactOddAsymptotic.Averaging.Ledger.corners
#print axioms ExactOddAsymptotic.Averaging.Ledger.plainSign
#print axioms ExactOddAsymptotic.Averaging.Ledger.mixed
#print axioms ExactOddAsymptotic.Averaging.Ledger.ceilingAt
#print axioms ExactOddAsymptotic.Averaging.Ledger.basic
#print axioms ExactOddAsymptotic.Averaging.Ledger.refined
#print axioms ExactOddAsymptotic.Averaging.Ledger.areas
#print axioms ExactOddAsymptotic.Averaging.Ledger.wallSupport
#print axioms ExactOddAsymptotic.Averaging.Ledger.cornerCorrection
#print axioms ExactOddAsymptotic.Averaging.Pencil.wr
#print axioms ExactOddAsymptotic.Averaging.Pencil.fifth_constant
#print axioms ExactOddAsymptotic.Averaging.Pencil.invariant
#print axioms ExactOddAsymptotic.Averaging.Pencil.selected
#print axioms ExactOddAsymptotic.Averaging.Pencil.common_row
#print axioms ExactOddAsymptotic.Averaging.Pencil.frobenius_kernel
#print axioms ExactOddAsymptotic.Averaging.Pencil.fifth_quotient
#print axioms ExactOddAsymptotic.Averaging.Pencil.fourth_reduction
#print axioms ExactOddAsymptotic.Averaging.Pencil.pencil
#print axioms ExactOddAsymptotic.Averaging.Pencil.signed_pencil
#print axioms ExactOddAsymptotic.Averaging.Projection.projection
#print axioms ExactOddAsymptotic.Averaging.Projection.disjoint_square
#print axioms ExactOddAsymptotic.Averaging.Projection.folded_square
#print axioms ExactOddAsymptotic.Averaging.Projection.mass_of_pairs
#print axioms ExactOddAsymptotic.Averaging.Reduction.FiveSeeds
#print axioms ExactOddAsymptotic.Averaging.Reduction.Residues
#print axioms ExactOddAsymptotic.Averaging.Reduction.MonicReduction
#print axioms ExactOddAsymptotic.Averaging.Reduction.lift
#print axioms ExactOddAsymptotic.Averaging.Reduction.fill
#print axioms ExactOddAsymptotic.Averaging.Reduction.span
#print axioms ExactOddAsymptotic.Averaging.Shared.determinant
#print axioms ExactOddAsymptotic.Averaging.Shared.collision
#print axioms ExactOddAsymptotic.Averaging.Shared.shifts
#print axioms ExactOddAsymptotic.Averaging.Shared.collisionCost
#print axioms ExactOddAsymptotic.Averaging.Shared.rowCount
#print axioms ExactOddAsymptotic.Averaging.Shared.squareSign
#print axioms ExactOddAsymptotic.Averaging.Shared.semiprimeGap
#print axioms ExactOddAsymptotic.Averaging.Shared.strictIntegerWindow
#print axioms ExactOddAsymptotic.Averaging.Windows.survives
#print axioms ExactOddAsymptotic.Averaging.Windows.slope
#print axioms ExactOddAsymptotic.Averaging.Windows.gain
#print axioms ExactOddAsymptotic.Averaging.Windows.lengths
#print axioms ExactOddAsymptotic.Averaging.Windows.ceiling
#print axioms ExactOddAsymptotic.Averaging.Windows.countingBarrier
#print axioms ExactOddAsymptotic.Averaging.Windows.coordinates
#print axioms ExactOddAsymptotic.Averaging.Windows.sieveRoom
#print axioms ExactOddAsymptotic.Averaging.Windows.sharePrime
#print axioms ExactOddAsymptotic.Averaging.Windows.shareUnion
#print axioms ExactOddAsymptotic.Averaging.Windows.boxesOnly
#print axioms ExactOddAsymptotic.Averaging.Windows.evenLength

end ExactOddAsymptotic.Averaging.Audit
