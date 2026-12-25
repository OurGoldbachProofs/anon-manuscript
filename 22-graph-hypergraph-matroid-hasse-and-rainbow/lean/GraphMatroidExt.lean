import GraphMatroidExtCore.AbelianRainbow
import GraphMatroidExtCore.AffineIsolation
import GraphMatroidExtCore.BoundaryF2e
import GraphMatroidExtCore.CentralTwist
import GraphMatroidExtCore.Deletion
import GraphMatroidExtCore.DiagonalBoundary
import GraphMatroidExtCore.DoubleCosets
import GraphMatroidExtCore.ElementaryMarks
import GraphMatroidExtCore.ExactProfiles
import GraphMatroidExtCore.HasseTaylor
import GraphMatroidExtCore.HeteroGrid
import GraphMatroidExtCore.Hypergraph
import GraphMatroidExtCore.LatticeCompression
import GraphMatroidExtCore.ListGrid
import GraphMatroidExtCore.MomentDegree
import GraphMatroidExtCore.NonAbelianRainbow
import GraphMatroidExtCore.PGroupRainbow
import GraphMatroidExtCore.ParityComplexity
import GraphMatroidExtCore.PlaneQuota
import GraphMatroidExtCore.ProjectiveLines
import GraphMatroidExtCore.ReducedLatin
import GraphMatroidExtCore.RotaCompletion
import GraphMatroidExtCore.RotaFour
import GraphMatroidExtCore.ScalarPeriods

#print axioms GraphMatroidExt.mapTwoVectors
#print axioms GraphMatroidExt.affineRigidity
#print axioms GraphMatroidExt.sharpEndCount
#print axioms GraphMatroidExt.scalarAvoidance
#print axioms GraphMatroidExt.oneLower
#print axioms GraphMatroidExt.oddBuckets
#print axioms GraphMatroidExt.selectorTest
#print axioms GraphMatroidExt.maskSpec
#print axioms GraphMatroidExt.boundaryF2e
#print axioms GraphMatroidExt.matrixSwitch
#print axioms GraphMatroidExt.twistPreserves
#print axioms GraphMatroidExt.twistMultiple
#print axioms GraphMatroidExt.extraPrime
#print axioms GraphMatroidExt.symmetricRemainder
#print axioms GraphMatroidExt.twoDeletion
#print axioms GraphMatroidExt.equationCopies
#print axioms GraphMatroidExt.satLinear
#print axioms GraphMatroidExt.symbolProjection
#print axioms GraphMatroidExt.orbitFree
#print axioms GraphMatroidExt.uniformMultiplicity
#print axioms GraphMatroidExt.multiplicityIndex
#print axioms GraphMatroidExt.taggedEq
#print axioms GraphMatroidExt.blockMultiplicity
#print axioms GraphMatroidExt.pinOneRow
#print axioms GraphMatroidExt.joinCancellation
#print axioms GraphMatroidExt.centralJoin
#print axioms GraphMatroidExt.elementarySupport
#print axioms GraphMatroidExt.elementaryQuota
#print axioms GraphMatroidExt.profileLift
#print axioms GraphMatroidExt.nonabelianProfile
#print axioms GraphMatroidExt.higherProfile
#print axioms GraphMatroidExt.hasseMonomial
#print axioms GraphMatroidExt.hasseThreshold
#print axioms GraphMatroidExt.firstExcess
#print axioms GraphMatroidExt.jetValue
#print axioms GraphMatroidExt.gridTest
#print axioms GraphMatroidExt.jetBudget
#print axioms GraphMatroidExt.sharpBudget
#print axioms GraphMatroidExt.heterogeneous
#print axioms GraphMatroidExt.normalizerMass
#print axioms GraphMatroidExt.identicalLoads
#print axioms GraphMatroidExt.quotaMark
#print axioms GraphMatroidExt.quotaLattice
#print axioms GraphMatroidExt.actionMultiple
#print axioms GraphMatroidExt.freeMass
#print axioms GraphMatroidExt.markSum
#print axioms GraphMatroidExt.recoverStabilizer
#print axioms GraphMatroidExt.latticeCompression
#print axioms GraphMatroidExt.lineCompression
#print axioms GraphMatroidExt.axisValue
#print axioms GraphMatroidExt.axisBound
#print axioms GraphMatroidExt.listHeterogeneous
#print axioms GraphMatroidExt.listExcess
#print axioms GraphMatroidExt.momentExpansion
#print axioms GraphMatroidExt.degreeFilter
#print axioms GraphMatroidExt.minimumMoment
#print axioms GraphMatroidExt.rebase
#print axioms GraphMatroidExt.unsplit
#print axioms GraphMatroidExt.fixedHomCongruence
#print axioms GraphMatroidExt.separate
#print axioms GraphMatroidExt.invariantPrime
#print axioms GraphMatroidExt.noncommutativePrime
#print axioms GraphMatroidExt.abelianPrime
#print axioms GraphMatroidExt.slotSelection
#print axioms GraphMatroidExt.edgeCriterion
#print axioms GraphMatroidExt.diagonalForm
#print axioms GraphMatroidExt.satToDiagonal
#print axioms GraphMatroidExt.memPrimeLines
#print axioms GraphMatroidExt.lineInPlane
#print axioms GraphMatroidExt.countPrimeLines
#print axioms GraphMatroidExt.planeQuota
#print axioms GraphMatroidExt.elementaryPlane
#print axioms GraphMatroidExt.lineCount
#print axioms GraphMatroidExt.signedValue
#print axioms GraphMatroidExt.reductionEight
#print axioms GraphMatroidExt.residuesEight
#print axioms GraphMatroidExt.valuationsEight
#print axioms GraphMatroidExt.completeLastBasis
#print axioms GraphMatroidExt.tensorCompletion
#print axioms GraphMatroidExt.tensorCase0
#print axioms GraphMatroidExt.tensorCase1
#print axioms GraphMatroidExt.tensorCase2
#print axioms GraphMatroidExt.tensorCase3
#print axioms GraphMatroidExt.tensorCase4
#print axioms GraphMatroidExt.tensorCase5
#print axioms GraphMatroidExt.tensorCase6
#print axioms GraphMatroidExt.tensorCase7
#print axioms GraphMatroidExt.tensorCase8
#print axioms GraphMatroidExt.tensorCase9
#print axioms GraphMatroidExt.tensorCase10
#print axioms GraphMatroidExt.tensorCase11
#print axioms GraphMatroidExt.tensorCase12
#print axioms GraphMatroidExt.tensorCase13
#print axioms GraphMatroidExt.tensorCase14
#print axioms GraphMatroidExt.tensorCase15
#print axioms GraphMatroidExt.tensorCase16
#print axioms GraphMatroidExt.tensorCase17
#print axioms GraphMatroidExt.tensorCase18
#print axioms GraphMatroidExt.tensorCase19
#print axioms GraphMatroidExt.tensorCase20
#print axioms GraphMatroidExt.tensorCase21
#print axioms GraphMatroidExt.tensorCase22
#print axioms GraphMatroidExt.tensorCase23
#print axioms GraphMatroidExt.tensorCase24
#print axioms GraphMatroidExt.tensorCase25
#print axioms GraphMatroidExt.tensorCase26
#print axioms GraphMatroidExt.tensorCase27
#print axioms GraphMatroidExt.tensorCase28
#print axioms GraphMatroidExt.tensorCase29
#print axioms GraphMatroidExt.tensorCase30
#print axioms GraphMatroidExt.tensorCase31
#print axioms GraphMatroidExt.tensorCase32
#print axioms GraphMatroidExt.tensorCase33
#print axioms GraphMatroidExt.tensorCase34
#print axioms GraphMatroidExt.tensorCase35
#print axioms GraphMatroidExt.tensorCase36
#print axioms GraphMatroidExt.tensorCase37
#print axioms GraphMatroidExt.tensorCase38
#print axioms GraphMatroidExt.tensorCase39
#print axioms GraphMatroidExt.tensorCase40
#print axioms GraphMatroidExt.tensorCase41
#print axioms GraphMatroidExt.tensorCase42
#print axioms GraphMatroidExt.tensorCase43
#print axioms GraphMatroidExt.tensorCase44
#print axioms GraphMatroidExt.tensorCase45
#print axioms GraphMatroidExt.tensorCase46
#print axioms GraphMatroidExt.tensorCase47
#print axioms GraphMatroidExt.tensorCase48
#print axioms GraphMatroidExt.tensorCase49
#print axioms GraphMatroidExt.tensorCase50
#print axioms GraphMatroidExt.periodDifference
#print axioms GraphMatroidExt.rankOneRigidity
#print axioms GraphMatroidExt.sameShear
#print axioms GraphMatroidExt.orbitBound
#print axioms GraphMatroidExt.flagValuation
#print axioms GraphMatroidExt.weightedRecursion
#print axioms GraphMatroidExt.rankTwoResidue
