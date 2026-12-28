import BostonMarkinMinimalRamificationLifting.BmrAffineBracket
import BostonMarkinMinimalRamificationLifting.BmrAffineDepth
import BostonMarkinMinimalRamificationLifting.BmrAffineLaw
import BostonMarkinMinimalRamificationLifting.BmrAffineSize
import BostonMarkinMinimalRamificationLifting.BmrAffineWitness
import BostonMarkinMinimalRamificationLifting.BmrAlgebraicFamily
import BostonMarkinMinimalRamificationLifting.BmrAssembly
import BostonMarkinMinimalRamificationLifting.BmrAugmentation
import BostonMarkinMinimalRamificationLifting.BmrBinaryWitness
import BostonMarkinMinimalRamificationLifting.BmrBracketChain
import BostonMarkinMinimalRamificationLifting.BmrCentralInvariance
import BostonMarkinMinimalRamificationLifting.BmrCentralStep
import BostonMarkinMinimalRamificationLifting.BmrCentralTower
import BostonMarkinMinimalRamificationLifting.BmrCoefficientField
import BostonMarkinMinimalRamificationLifting.BmrCoefficientTable
import BostonMarkinMinimalRamificationLifting.BmrCorrection
import BostonMarkinMinimalRamificationLifting.BmrCubeWindows
import BostonMarkinMinimalRamificationLifting.BmrDegreeBudget
import BostonMarkinMinimalRamificationLifting.BmrDiagonal
import BostonMarkinMinimalRamificationLifting.BmrDiagonalClass
import BostonMarkinMinimalRamificationLifting.BmrDiagonalMaps
import BostonMarkinMinimalRamificationLifting.BmrDiagonalObstruction
import BostonMarkinMinimalRamificationLifting.BmrDiagonalRank
import BostonMarkinMinimalRamificationLifting.BmrDiagonalSize
import BostonMarkinMinimalRamificationLifting.BmrDiagonalTheorem
import BostonMarkinMinimalRamificationLifting.BmrDyadicLog
import BostonMarkinMinimalRamificationLifting.BmrExtraRow
import BostonMarkinMinimalRamificationLifting.BmrFieldGrid
import BostonMarkinMinimalRamificationLifting.BmrFiniteWords
import BostonMarkinMinimalRamificationLifting.BmrFox
import BostonMarkinMinimalRamificationLifting.BmrGeneration
import BostonMarkinMinimalRamificationLifting.BmrGradedBracket
import BostonMarkinMinimalRamificationLifting.BmrGradedSolve
import BostonMarkinMinimalRamificationLifting.BmrGrid
import BostonMarkinMinimalRamificationLifting.BmrInterfaces
import BostonMarkinMinimalRamificationLifting.BmrJacobian
import BostonMarkinMinimalRamificationLifting.BmrJet
import BostonMarkinMinimalRamificationLifting.BmrJetAxis
import BostonMarkinMinimalRamificationLifting.BmrJetBracket
import BostonMarkinMinimalRamificationLifting.BmrJetClass
import BostonMarkinMinimalRamificationLifting.BmrJetEvaluation
import BostonMarkinMinimalRamificationLifting.BmrJetFibre
import BostonMarkinMinimalRamificationLifting.BmrJetObstruction
import BostonMarkinMinimalRamificationLifting.BmrJetRelation
import BostonMarkinMinimalRamificationLifting.BmrJetSize
import BostonMarkinMinimalRamificationLifting.BmrLaurent
import BostonMarkinMinimalRamificationLifting.BmrLaurentCorrection
import BostonMarkinMinimalRamificationLifting.BmrLaurentWall
import BostonMarkinMinimalRamificationLifting.BmrLayers
import BostonMarkinMinimalRamificationLifting.BmrLieError
import BostonMarkinMinimalRamificationLifting.BmrLinearSolve
import BostonMarkinMinimalRamificationLifting.BmrLocalProjection
import BostonMarkinMinimalRamificationLifting.BmrLocalRows
import BostonMarkinMinimalRamificationLifting.BmrMarkRelation
import BostonMarkinMinimalRamificationLifting.BmrMatrixDescent
import BostonMarkinMinimalRamificationLifting.BmrMinimality
import BostonMarkinMinimalRamificationLifting.BmrPolynomialLift
import BostonMarkinMinimalRamificationLifting.BmrPrincipalUnits
import BostonMarkinMinimalRamificationLifting.BmrProjectionDepth
import BostonMarkinMinimalRamificationLifting.BmrPureRows
import BostonMarkinMinimalRamificationLifting.BmrRankComparison
import BostonMarkinMinimalRamificationLifting.BmrRankLower
import BostonMarkinMinimalRamificationLifting.BmrRankUpdate
import BostonMarkinMinimalRamificationLifting.BmrResponse
import BostonMarkinMinimalRamificationLifting.BmrRestrictedPower
import BostonMarkinMinimalRamificationLifting.BmrSchurBudget
import BostonMarkinMinimalRamificationLifting.BmrSemiabelian
import BostonMarkinMinimalRamificationLifting.BmrSharpness
import BostonMarkinMinimalRamificationLifting.BmrSlopeEvaluation
import BostonMarkinMinimalRamificationLifting.BmrStableRows
import BostonMarkinMinimalRamificationLifting.BmrSupport
import BostonMarkinMinimalRamificationLifting.BmrTameEight
import BostonMarkinMinimalRamificationLifting.BmrTameEquation
import BostonMarkinMinimalRamificationLifting.BmrTameRows
import BostonMarkinMinimalRamificationLifting.BmrTranslation
import BostonMarkinMinimalRamificationLifting.BmrTruncation
import BostonMarkinMinimalRamificationLifting.BmrUnbounded
import BostonMarkinMinimalRamificationLifting.BmrWordAssociativity
import BostonMarkinMinimalRamificationLifting.BmrWordOrder
import BostonMarkinMinimalRamificationLifting.BmrWordProduct
import BostonMarkinMinimalRamificationLifting.BmrWordRing
import BostonMarkinMinimalRamificationLifting.BmrWordValuation
import BostonMarkinMinimalRamificationLifting.BmrZassenhaus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BostonMarkinMinimalRamificationLifting

-- Here d counts the primes in addition to 2 and 113.
theorem minimal_family (d : ℕ) (kw : KroneckerWeberAbelianization)
    (grh : DirichletGRH) (estimate : GRHChebotarev)
    (arithmetic : ∀ s : Index d → ℕ, GoodSupport s → ∃ F : FrobeniusSystem d,
      KochShafarevichPresentation s F ∧ HigherMasseyRealization F ∧ CyclotomicFrobenius F) :
    ∃ S : Finset ℕ, S.card = d+2 ∧ (∀ p ∈ S, p < (d+5)^3) ∧
      ∀ c ≥ 3, ∀ N : ℕ, ∃ m, N < Nat.card (model c m d) ∧ IsPGroup 2 (model c m d) ∧
        Group.nilpotencyClass (model c m d) = c ∧ ¬ Semiabelian (model c m d) ∧
        Group.rank (model c m d) = d+2 ∧
        Group.rank (Group.Abelianization (model c m d)) = d+2 ∧
        Realizes (model c m d) S ∧
        ∀ T, Realizes (model c m d) T → S.card ≤ T.card := by
  obtain ⟨_,_,S,_,hS,hp,h⟩ := in_cubes d kw (estimate grh) arithmetic
  refine ⟨S,hS,hp,?_⟩
  intro c hc N
  obtain ⟨m,hm,ht,hcl,hsa,hr,hab⟩ := diagonal_family c d N hc
  refine ⟨m,hm,ht,hcl,hsa,hr,hab,h c m,?_⟩
  intro T hT
  rw [hS,← hab]
  exact kw _ _ hT

end BostonMarkinMinimalRamificationLifting
