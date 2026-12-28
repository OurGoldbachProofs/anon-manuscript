import SolvableDescentAndGrunwaldSystems.SdgAdaptive
import SolvableDescentAndGrunwaldSystems.SdgAdjacent
import SolvableDescentAndGrunwaldSystems.SdgAdjacentKernel
import SolvableDescentAndGrunwaldSystems.SdgAlternating
import SolvableDescentAndGrunwaldSystems.SdgAlternation
import SolvableDescentAndGrunwaldSystems.SdgAvoidance
import SolvableDescentAndGrunwaldSystems.SdgBaseRank
import SolvableDescentAndGrunwaldSystems.SdgBinaryCube
import SolvableDescentAndGrunwaldSystems.SdgBinaryDefects
import SolvableDescentAndGrunwaldSystems.SdgBoundary
import SolvableDescentAndGrunwaldSystems.SdgBoundedPrime
import SolvableDescentAndGrunwaldSystems.SdgCentralCoordinates
import SolvableDescentAndGrunwaldSystems.SdgCentralSpan
import SolvableDescentAndGrunwaldSystems.SdgCocycleExtraction
import SolvableDescentAndGrunwaldSystems.SdgColumnDegree
import SolvableDescentAndGrunwaldSystems.SdgCommuting
import SolvableDescentAndGrunwaldSystems.SdgCoset
import SolvableDescentAndGrunwaldSystems.SdgCovers
import SolvableDescentAndGrunwaldSystems.SdgCramer
import SolvableDescentAndGrunwaldSystems.SdgCubeLift
import SolvableDescentAndGrunwaldSystems.SdgCubeOrdinary
import SolvableDescentAndGrunwaldSystems.SdgCupProducts
import SolvableDescentAndGrunwaldSystems.SdgDefect
import SolvableDescentAndGrunwaldSystems.SdgDeterminant
import SolvableDescentAndGrunwaldSystems.SdgDisjointPairs
import SolvableDescentAndGrunwaldSystems.SdgFaces
import SolvableDescentAndGrunwaldSystems.SdgFiltration
import SolvableDescentAndGrunwaldSystems.SdgFrobenius
import SolvableDescentAndGrunwaldSystems.SdgGauge
import SolvableDescentAndGrunwaldSystems.SdgGridAffine
import SolvableDescentAndGrunwaldSystems.SdgIndicator
import SolvableDescentAndGrunwaldSystems.SdgIntegration
import SolvableDescentAndGrunwaldSystems.SdgInterfaces
import SolvableDescentAndGrunwaldSystems.SdgInvolution
import SolvableDescentAndGrunwaldSystems.SdgJacobianWall
import SolvableDescentAndGrunwaldSystems.SdgJointControl
import SolvableDescentAndGrunwaldSystems.SdgLaurent
import SolvableDescentAndGrunwaldSystems.SdgLinearity
import SolvableDescentAndGrunwaldSystems.SdgLocalPairing
import SolvableDescentAndGrunwaldSystems.SdgLocalReduction
import SolvableDescentAndGrunwaldSystems.SdgMinor
import SolvableDescentAndGrunwaldSystems.SdgMultiplicative
import SolvableDescentAndGrunwaldSystems.SdgNonlinear
import SolvableDescentAndGrunwaldSystems.SdgOrbit
import SolvableDescentAndGrunwaldSystems.SdgOrientation
import SolvableDescentAndGrunwaldSystems.SdgPerfect
import SolvableDescentAndGrunwaldSystems.SdgPlaneBound
import SolvableDescentAndGrunwaldSystems.SdgPlaneCount
import SolvableDescentAndGrunwaldSystems.SdgPlaneEncoding
import SolvableDescentAndGrunwaldSystems.SdgPlaneNormalization
import SolvableDescentAndGrunwaldSystems.SdgPrimeMass
import SolvableDescentAndGrunwaldSystems.SdgPrimeObstruction
import SolvableDescentAndGrunwaldSystems.SdgPrimeSequence
import SolvableDescentAndGrunwaldSystems.SdgProductGrid
import SolvableDescentAndGrunwaldSystems.SdgQuaternion
import SolvableDescentAndGrunwaldSystems.SdgQuotient
import SolvableDescentAndGrunwaldSystems.SdgRealization
import SolvableDescentAndGrunwaldSystems.SdgResidueWall
import SolvableDescentAndGrunwaldSystems.SdgRestriction
import SolvableDescentAndGrunwaldSystems.SdgRowCount
import SolvableDescentAndGrunwaldSystems.SdgRowNormalization
import SolvableDescentAndGrunwaldSystems.SdgSharpness
import SolvableDescentAndGrunwaldSystems.SdgShortAxis
import SolvableDescentAndGrunwaldSystems.SdgSignPrescription
import SolvableDescentAndGrunwaldSystems.SdgSignedProgramming
import SolvableDescentAndGrunwaldSystems.SdgSimple
import SolvableDescentAndGrunwaldSystems.SdgSmithBounds
import SolvableDescentAndGrunwaldSystems.SdgSmithCounting
import SolvableDescentAndGrunwaldSystems.SdgSpecialization
import SolvableDescentAndGrunwaldSystems.SdgSplitting
import SolvableDescentAndGrunwaldSystems.SdgSubdivision
import SolvableDescentAndGrunwaldSystems.SdgSymbolPullback
import SolvableDescentAndGrunwaldSystems.SdgSymbolSum
import SolvableDescentAndGrunwaldSystems.SdgTameDefect
import SolvableDescentAndGrunwaldSystems.SdgTamePair
import SolvableDescentAndGrunwaldSystems.SdgTernarySeven
import SolvableDescentAndGrunwaldSystems.SdgThinFailure
import SolvableDescentAndGrunwaldSystems.SdgTileBudget
import SolvableDescentAndGrunwaldSystems.SdgTranslation
import SolvableDescentAndGrunwaldSystems.SdgTrilinear
import SolvableDescentAndGrunwaldSystems.SdgVariation
import SolvableDescentAndGrunwaldSystems.SdgWangClass
import SolvableDescentAndGrunwaldSystems.SdgWangPowers
import SolvableDescentAndGrunwaldSystems.SdgWangReciprocity
import SolvableDescentAndGrunwaldSystems.SdgWangRoots
import SolvableDescentAndGrunwaldSystems.SdgWangVariation
import SolvableDescentAndGrunwaldSystems.SdgWholeGrid
import SolvableDescentAndGrunwaldSystems.SdgZeroFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Joint variation control on a prime grid, followed by the arithmetic transfer. -/
theorem controlled_descent {V Γ G X K I : Type} [Group Γ] [Group G] [Group.IsSolvable G]
    [TopologicalSpace Γ] [TopologicalSpace G] [Field K] [Fintype K] [Finite I]
    (L : V → Type) [∀ v, Group (L v)] (res : ∀ v, L v →* Γ)
    (prescribed : ∀ v, L v →* G) (compatible : X → Prop) (places : Finset V)
    (inv : V → X → K) (transfer : SolvableDescentTransfer L res prescribed compatible places inv)
    {m n r : ℕ}
    (M : Matrix (Fin m × Fin n × Fin r) (Fin m × Fin n × Fin r) (MvPolynomial I K))
    (d : I → Fin m × Fin n × Fin r → ℕ) (hd : columnBudget M d)
    (u : I → LaurentSeries K) (hu : ((MvPolynomial.aeval u).toRingHom.mapMatrix M).det ≠ 0)
    (P : (I → K) → (Fin m × Fin n × Fin r → K) →
      Fin (m+1) → Fin (n+1) → Fin (r+1) → X)
    (hp : ∀ x y i j k, compatible (P x y i j k))
    (hm : ∀ x y,
      tableVector (adjacent (fun i j k => ∑ v ∈ places, inv v (P x y i j k))) -
      tableVector (adjacent (fun i j k => ∑ v ∈ places, inv v (P x 0 i j k))) =
        ((MvPolynomial.eval x).mapMatrix M).mulVec y)
    (hc : (((Fintype.card K - 1) ^ (r+1)) ^ (n+1)) ^ (m+1) <
      ((Fintype.card K ^ r) ^ n) ^ m) :
    ∃ ρ, LocalGrunwaldSpec L res prescribed ρ := by
  obtain ⟨x,y,h⟩ := smith_control M d hd u hu
    (fun x y i j k => ∑ v ∈ places, inv v (P x y i j k)) hm hc
  obtain ⟨i,j,k,hz⟩ := h 0
  exact transfer inferInstance _ (hp x y i j k) hz

theorem bounded_selection {E : Type} [Field E] [NumberField E] (gate : List ℕ → ℕ → Prop)
    (B T : ℕ) (hd : DirichletGRH) (he : DedekindERH E)
    (estimate : DirichletGRH → DedekindERH E → ∀ L, L.length < T →
      history (allowedPrime gate B) L → stepEstimate gate B L) :
    ∃ L : List ℕ, L.length = T ∧ L.Nodup ∧ (∀ p ∈ L, p ≤ B ∧ Nat.Prime p) ∧
      history gate L := by
  obtain ⟨L,hl,h⟩ := sequence_window gate B T (estimate hd he)
  exact ⟨L,hl,history_nodup L h,history_in_window L h,fun a p b e => (h a p b e).2.2.2⟩

theorem ternary_descent {X : Type*} (f : X → Fin 7 → Fin 7 → Fin 7 → ZMod 3)
    (ok : X → Prop) (h : ∀ g, ∃ x, ok x ∧ adjacent (f x) = g) :
    ∃ x i j k, ok x ∧ f x i j k = 0 := by
  obtain ⟨g,hg⟩ := seven_suffices
  exact customizable_zero f ok g hg (h g)

end SolvableDescentAndGrunwaldSystems
