module

public import SingmasterPascalAndErdosMoserSystems.SpmBinaryReduction
public import SingmasterPascalAndErdosMoserSystems.SpmBinAsymptotic
public import SingmasterPascalAndErdosMoserSystems.SpmBinBoxes
public import SingmasterPascalAndErdosMoserSystems.SpmBinCenter
public import SingmasterPascalAndErdosMoserSystems.SpmBinChain
public import SingmasterPascalAndErdosMoserSystems.SpmBinClassification
public import SingmasterPascalAndErdosMoserSystems.SpmBinDescent
public import SingmasterPascalAndErdosMoserSystems.SpmBinDiagonal
public import SingmasterPascalAndErdosMoserSystems.SpmBinFamily
public import SingmasterPascalAndErdosMoserSystems.SpmBinFiber
public import SingmasterPascalAndErdosMoserSystems.SpmBinFibonacci
public import SingmasterPascalAndErdosMoserSystems.SpmBinGaps
public import SingmasterPascalAndErdosMoserSystems.SpmBinLind
public import SingmasterPascalAndErdosMoserSystems.SpmBinLogBound
public import SingmasterPascalAndErdosMoserSystems.SpmBinMirror
public import SingmasterPascalAndErdosMoserSystems.SpmBinPowers
public import SingmasterPascalAndErdosMoserSystems.SpmBinRatio
public import SingmasterPascalAndErdosMoserSystems.SpmBinRecord
public import SingmasterPascalAndErdosMoserSystems.SpmBinRecordValues
public import SingmasterPascalAndErdosMoserSystems.SpmBinRows
public import SingmasterPascalAndErdosMoserSystems.SpmBinWindow
public import SingmasterPascalAndErdosMoserSystems.SpmBranch
public import SingmasterPascalAndErdosMoserSystems.SpmChartGenus
public import SingmasterPascalAndErdosMoserSystems.SpmCubicCritical
public import SingmasterPascalAndErdosMoserSystems.SpmCurve
public import SingmasterPascalAndErdosMoserSystems.SpmEdge
public import SingmasterPascalAndErdosMoserSystems.SpmEmBlocks
public import SingmasterPascalAndErdosMoserSystems.SpmEmBounds
public import SingmasterPascalAndErdosMoserSystems.SpmEmConclusions
public import SingmasterPascalAndErdosMoserSystems.SpmEmCorrection
public import SingmasterPascalAndErdosMoserSystems.SpmEmCutoff
public import SingmasterPascalAndErdosMoserSystems.SpmEmDescent
public import SingmasterPascalAndErdosMoserSystems.SpmEmDivisibility
public import SingmasterPascalAndErdosMoserSystems.SpmEmEquation
public import SingmasterPascalAndErdosMoserSystems.SpmEmExamples
public import SingmasterPascalAndErdosMoserSystems.SpmEmExponential
public import SingmasterPascalAndErdosMoserSystems.SpmEmGrowth
public import SingmasterPascalAndErdosMoserSystems.SpmEmHalf
public import SingmasterPascalAndErdosMoserSystems.SpmEmIntersections
public import SingmasterPascalAndErdosMoserSystems.SpmEmLift
public import SingmasterPascalAndErdosMoserSystems.SpmEmMinus
public import SingmasterPascalAndErdosMoserSystems.SpmEmMoser
public import SingmasterPascalAndErdosMoserSystems.SpmEmMultiplier
public import SingmasterPascalAndErdosMoserSystems.SpmEmOddTest
public import SingmasterPascalAndErdosMoserSystems.SpmEmOmega
public import SingmasterPascalAndErdosMoserSystems.SpmEmPlus
public import SingmasterPascalAndErdosMoserSystems.SpmEmPrimary
public import SingmasterPascalAndErdosMoserSystems.SpmEmProduct
public import SingmasterPascalAndErdosMoserSystems.SpmEmReciprocal
public import SingmasterPascalAndErdosMoserSystems.SpmEmReflect
public import SingmasterPascalAndErdosMoserSystems.SpmEmResidue
public import SingmasterPascalAndErdosMoserSystems.SpmEmSieve
public import SingmasterPascalAndErdosMoserSystems.SpmEmSummation
public import SingmasterPascalAndErdosMoserSystems.SpmEmTail
public import SingmasterPascalAndErdosMoserSystems.SpmEmTwins
public import SingmasterPascalAndErdosMoserSystems.SpmEmValuation
public import SingmasterPascalAndErdosMoserSystems.SpmEnvelope
public import SingmasterPascalAndErdosMoserSystems.SpmExponents
public import SingmasterPascalAndErdosMoserSystems.SpmFixedBounds
public import SingmasterPascalAndErdosMoserSystems.SpmInterfaces
public import SingmasterPascalAndErdosMoserSystems.SpmInterlace
public import SingmasterPascalAndErdosMoserSystems.SpmLaurent
public import SingmasterPascalAndErdosMoserSystems.SpmPowerHeight
public import SingmasterPascalAndErdosMoserSystems.SpmResidual
public import SingmasterPascalAndErdosMoserSystems.SpmSquare
public import SingmasterPascalAndErdosMoserSystems.SpmPeak
public import SingmasterPascalAndErdosMoserSystems.SpmPeakEscape
public import SingmasterPascalAndErdosMoserSystems.SpmPeakOrder
public import SingmasterPascalAndErdosMoserSystems.SpmPeakFiber
public import SingmasterPascalAndErdosMoserSystems.SpmCriticalCount
public import SingmasterPascalAndErdosMoserSystems.SpmMarked
public import SingmasterPascalAndErdosMoserSystems.SpmRH
public import SingmasterPascalAndErdosMoserSystems.SpmWall
public import SingmasterPascalAndErdosMoserSystems.SpmCore
public import SingmasterPascalAndErdosMoserSystems.SpmRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

public section

namespace Spm

/-- A growing prefix is available without a uniform height estimate.
No lower rate of growth for this prefix is asserted. -/
theorem growing_prefix (bulk : MRSTTBulkBound) (binary : BinaryHeightInput)
    (curves : PairHeightInput) {e : ℝ} (he : 0 < e) (hu : e < 1) :
    ∃ j : ℕ → ℕ, (∀ K, ∃ T, ∀ t > T, K ≤ j t) ∧
      ∃ T, ∀ t > T, 1 < t → N t ≤ 8 + 2*(residual e (j t) t).card := by
  choose g hg using fun K => residual_reduction bulk binary curves he hu K
  let j := fun t => Nat.findGreatest (fun K => g K < t) t
  refine ⟨j, ?_, g 0, ?_⟩
  · intro K
    refine ⟨max K (g K), fun t h => ?_⟩
    exact Nat.le_findGreatest (P := fun i => g i < t) (by omega : K ≤ t) (by omega : g K < t)
  · intro t h ht
    have a : g (j t) < t :=
      Nat.findGreatest_spec (P := fun i => g i < t) (Nat.zero_le t) h
    exact hg (j t) t a ht

end Spm
