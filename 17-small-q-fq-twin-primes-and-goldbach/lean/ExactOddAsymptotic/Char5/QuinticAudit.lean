import ExactOddAsymptotic.Char5.QuinticEnergy
import ExactOddAsymptotic.Char5.QuinticInputs
import ExactOddAsymptotic.Char5.QuinticJets
import ExactOddAsymptotic.Char5.QuinticLedger
import ExactOddAsymptotic.Char5.QuinticMarkedInputs
import ExactOddAsymptotic.Char5.QuinticReduction
import ExactOddAsymptotic.Char5.QuinticWindow
import ExactOddAsymptotic.Char5.QuinticWronskian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Char5.QuinticAudit

#print axioms ExactOddAsymptotic.Char5.QuinticEnergy.projection
#print axioms ExactOddAsymptotic.Char5.QuinticEnergy.disjoint_square
#print axioms ExactOddAsymptotic.Char5.QuinticEnergy.folded_square
#print axioms ExactOddAsymptotic.Char5.QuinticEnergy.mass_of_pairs
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.monics
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.factor
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.smooth
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.rough
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.sameTop
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.exactClass
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.SmoothInput
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.HayesInput
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.WeilInput
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.mobius
#print axioms ExactOddAsymptotic.Char5.QuinticInputs.SawinInput
#print axioms ExactOddAsymptotic.Char5.QuinticJets.Coefficients
#print axioms ExactOddAsymptotic.Char5.QuinticJets.solves
#print axioms ExactOddAsymptotic.Char5.QuinticJets.jet_unique
#print axioms ExactOddAsymptotic.Char5.QuinticJets.one_jet
#print axioms ExactOddAsymptotic.Char5.QuinticJets.unit_lines
#print axioms ExactOddAsymptotic.Char5.QuinticJets.diff
#print axioms ExactOddAsymptotic.Char5.QuinticJets.fourth_difference
#print axioms ExactOddAsymptotic.Char5.QuinticLedger.common_rounding
#print axioms ExactOddAsymptotic.Char5.QuinticLedger.refined_rounding
#print axioms ExactOddAsymptotic.Char5.QuinticLedger.plain_margin
#print axioms ExactOddAsymptotic.Char5.QuinticLedger.two_block_deficit
#print axioms ExactOddAsymptotic.Char5.QuinticLedger.area_change
#print axioms ExactOddAsymptotic.Char5.QuinticLedger.restored_balance
#print axioms ExactOddAsymptotic.Char5.QuinticLedger.no_mixed_cancellation
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.Test
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.Family
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.admissible
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.estimate
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.mass
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.sign
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.signed
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.unsigned
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.prime
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.ComparisonInput
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.MinimalInput
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.HalfInput
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.piecewiseAffine
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.high
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.doubleCusp
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.fourthMoment
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.RegionInput
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.SpectralInputs
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.kernelTest
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.compressed
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.difference
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.CompressionInput
#print axioms ExactOddAsymptotic.Char5.QuinticMarkedInputs.transfer
#print axioms ExactOddAsymptotic.Char5.QuinticReduction.erase_union
#print axioms ExactOddAsymptotic.Char5.QuinticReduction.centered
#print axioms ExactOddAsymptotic.Char5.QuinticReduction.low_cancel
#print axioms ExactOddAsymptotic.Char5.QuinticReduction.envelope
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.inside
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.left
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.gap
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.high_corner
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.row_margins
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.selection_limit
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.old_direction_limit
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.surviving_coordinates
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.square_margins
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.split_union
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.even_pair
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.old_witness
#print axioms ExactOddAsymptotic.Char5.QuinticWindow.discrete_split
#print axioms ExactOddAsymptotic.Char5.QuinticWronskian.wr
#print axioms ExactOddAsymptotic.Char5.QuinticWronskian.fifth_constant
#print axioms ExactOddAsymptotic.Char5.QuinticWronskian.invariant
#print axioms ExactOddAsymptotic.Char5.QuinticWronskian.selected
#print axioms ExactOddAsymptotic.Char5.QuinticWronskian.common_row
#print axioms ExactOddAsymptotic.Char5.QuinticWronskian.frobenius_kernel
#print axioms ExactOddAsymptotic.Char5.QuinticWronskian.fifth_quotient
#print axioms ExactOddAsymptotic.Char5.QuinticWronskian.fourth_reduction
#print axioms ExactOddAsymptotic.Char5.QuinticWronskian.pencil
#print axioms ExactOddAsymptotic.Char5.QuinticWronskian.signed_pencil

end ExactOddAsymptotic.Char5.QuinticAudit
