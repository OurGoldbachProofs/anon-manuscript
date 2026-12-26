import SignedFrontier
import ExtraResults
import CheckDrop
import CheckTail
import RecordSavings
import MixedRecords
import NormalMap
import FoldBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace JointResults

#print axioms RecordSavings.commonPart
#print axioms RecordSavings.restriction
#print axioms RecordSavings.third
#print axioms RecordSavings.other
#print axioms RecordSavings.discard
#print axioms RecordSavings.projected
#print axioms RecordSavings.fee
#print axioms RecordSavings.discount
#print axioms RecordSavings.crowded
#print axioms RecordSavings.genericCost
#print axioms RecordSavings.face
#print axioms MixedRecords.twoMax
#print axioms MixedRecords.allShort
#print axioms MixedRecords.combine
#print axioms MixedRecords.small
#print axioms MixedRecords.large
#print axioms MixedRecords.early
#print axioms MixedRecords.late
#print axioms MixedRecords.interval
#print axioms MixedRecords.junctions
#print axioms NormalMap.inverse
#print axioms NormalMap.liesOn
#print axioms FoldBounds.one
#print axioms FoldBounds.two
#print axioms FoldBounds.three
#print axioms FoldBounds.turns
#print axioms FoldBounds.pairing
#print axioms FoldBounds.direction
#print axioms FoldBounds.room
#print axioms FoldBounds.binary
#print axioms FoldBounds.ternary
#print axioms FoldBounds.choose
#print axioms FoldBounds.width

end JointResults
