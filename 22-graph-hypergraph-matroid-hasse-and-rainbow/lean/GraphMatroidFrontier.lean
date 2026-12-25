import GraphMatroidFrontierCore.BooleanForms
import GraphMatroidFrontierCore.Coordinates
import GraphMatroidFrontierCore.CountDigits
import GraphMatroidFrontierCore.CubeGroup
import GraphMatroidFrontierCore.Eight
import GraphMatroidFrontierCore.FiveTensor
import GraphMatroidFrontierCore.Lifts
import GraphMatroidFrontierCore.Lines
import GraphMatroidFrontierCore.LocalTrace
import GraphMatroidFrontierCore.OddOrder
import GraphMatroidFrontierCore.Packets
import GraphMatroidFrontierCore.Parabola
import GraphMatroidFrontierCore.Pinned
import GraphMatroidFrontierCore.Projection
import GraphMatroidFrontierCore.RowSearch
import GraphMatroidFrontierCore.SecondTensor
import GraphMatroidFrontierCore.Seventh
import GraphMatroidFrontierCore.ShiftAction
import GraphMatroidFrontierCore.ShiftBounds
import GraphMatroidFrontierCore.TraceDigits

#print axioms GraphMatroidFrontier.bitZero
#print axioms GraphMatroidFrontier.singleBit
#print axioms GraphMatroidFrontier.polarization
#print axioms GraphMatroidFrontier.zeroPair
#print axioms GraphMatroidFrontier.quadraticVanish
#print axioms GraphMatroidFrontier.twoTests
#print axioms GraphMatroidFrontier.feasible
#print axioms GraphMatroidFrontier.boundedTests
#print axioms GraphMatroidFrontier.cubicTests
#print axioms GraphMatroidFrontier.PairData.wrapped
#print axioms GraphMatroidFrontier.PairData.swapPair
#print axioms GraphMatroidFrontier.PairData.wordInj
#print axioms GraphMatroidFrontier.PairData.wordMul
#print axioms GraphMatroidFrontier.byCoords
#print axioms GraphMatroidFrontier.heisenbergDigit
#print axioms GraphMatroidFrontier.modularDigit
#print axioms GraphMatroidFrontier.rankTwoDigit
#print axioms GraphMatroidFrontier.frobeniusDigit
#print axioms GraphMatroidFrontier.eightDigit
#print axioms GraphMatroidFrontier.smallCenter
#print axioms GraphMatroidFrontier.powersCentral
#print axioms GraphMatroidFrontier.PairData.zmodPower
#print axioms GraphMatroidFrontier.PairData.zcast
#print axioms GraphMatroidFrontier.PairData.za
#print axioms GraphMatroidFrontier.PairData.zi
#print axioms GraphMatroidFrontier.PairData.zc
#print axioms GraphMatroidFrontier.PairData.zsur
#print axioms GraphMatroidFrontier.PairData.pass
#print axioms GraphMatroidFrontier.PairData.oddPower
#print axioms GraphMatroidFrontier.PairData.normalize
#print axioms GraphMatroidFrontier.pairExists
#print axioms GraphMatroidFrontier.pointsAll
#print axioms GraphMatroidFrontier.tableEight
#print axioms GraphMatroidFrontier.nonabelianEight
#print axioms GraphMatroidFrontier.nonabelianCube
#print axioms GraphMatroidFrontier.Tensor.exceptional
#print axioms GraphMatroidFrontier.liftBij
#print axioms GraphMatroidFrontier.transport
#print axioms GraphMatroidFrontier.bumpInj
#print axioms GraphMatroidFrontier.onSupport
#print axioms GraphMatroidFrontier.rowSize
#print axioms GraphMatroidFrontier.exhaustRow
#print axioms GraphMatroidFrontier.fullProgression
#print axioms GraphMatroidFrontier.zeroAffine
#print axioms GraphMatroidFrontier.periodStructure
#print axioms GraphMatroidFrontier.periodBound
#print axioms GraphMatroidFrontier.tableDigit
#print axioms GraphMatroidFrontier.allDigits
#print axioms GraphMatroidFrontier.normSquare
#print axioms GraphMatroidFrontier.smallWeight
#print axioms GraphMatroidFrontier.highWeight
#print axioms GraphMatroidFrontier.evenLog
#print axioms GraphMatroidFrontier.shortStrip
#print axioms GraphMatroidFrontier.triangleObstruction
#print axioms GraphMatroidFrontier.burnside
#print axioms GraphMatroidFrontier.equivariantFactor
#print axioms GraphMatroidFrontier.oddCube
#print axioms GraphMatroidFrontier.cardFibers
#print axioms GraphMatroidFrontier.dvdFibers
#print axioms GraphMatroidFrontier.sameSize
#print axioms GraphMatroidFrontier.Moves.eqBlock
#print axioms GraphMatroidFrontier.Moves.inBlock
#print axioms GraphMatroidFrontier.Moves.blockDvd
#print axioms GraphMatroidFrontier.Moves.byBlocks
#print axioms GraphMatroidFrontier.Moves.free
#print axioms GraphMatroidFrontier.twoUnit
#print axioms GraphMatroidFrontier.parabola
#print axioms GraphMatroidFrontier.additiveScalar
#print axioms GraphMatroidFrontier.graphForm
#print axioms GraphMatroidFrontier.pointedCount
#print axioms GraphMatroidFrontier.loc_zero
#print axioms GraphMatroidFrontier.loc_join
#print axioms GraphMatroidFrontier.loc_bij
#print axioms GraphMatroidFrontier.rotate_join
#print axioms GraphMatroidFrontier.rotate_inj
#print axioms GraphMatroidFrontier.block_power
#print axioms GraphMatroidFrontier.slide_mem
#print axioms GraphMatroidFrontier.periodic
#print axioms GraphMatroidFrontier.splitClear
#print axioms GraphMatroidFrontier.searchCount
#print axioms GraphMatroidFrontier.searchAll
#print axioms GraphMatroidFrontier.Companion.secondOrbit
#print axioms GraphMatroidFrontier.quadraticKitBound
#print axioms GraphMatroidFrontier.fifth
#print axioms GraphMatroidFrontier.orbitNontrivial
#print axioms GraphMatroidFrontier.seventh
#print axioms GraphMatroidFrontier.composition
#print axioms GraphMatroidFrontier.walk
#print axioms GraphMatroidFrontier.fixedStill
#print axioms GraphMatroidFrontier.kitDvd
#print axioms GraphMatroidFrontier.neighbor
#print axioms GraphMatroidFrontier.colHit
#print axioms GraphMatroidFrontier.symHit
#print axioms GraphMatroidFrontier.pureSame
#print axioms GraphMatroidFrontier.uniquePure
#print axioms GraphMatroidFrontier.manyPure
#print axioms GraphMatroidFrontier.largeLine
#print axioms GraphMatroidFrontier.fourShifts
#print axioms GraphMatroidFrontier.threeCycles
#print axioms GraphMatroidFrontier.voltage
#print axioms GraphMatroidFrontier.firstDigit
#print axioms GraphMatroidFrontier.mixedTrace
#print axioms GraphMatroidFrontier.traceDigit
#print axioms GraphMatroidFrontier.coefficient
#print axioms GraphMatroidFrontier.centralFactor
#print axioms GraphMatroidFrontier.reduceEquality
#print axioms GraphMatroidFrontier.halve
#print axioms GraphMatroidFrontier.reducedDigit
