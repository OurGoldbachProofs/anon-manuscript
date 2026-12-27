import SerreUniformitySiegelAndNonSplitCartan.SusAdelicBound
import SerreUniformitySiegelAndNonSplitCartan.SusUAssembly
import SerreUniformitySiegelAndNonSplitCartan.SusCMonomial
import SerreUniformitySiegelAndNonSplitCartan.SusCNormalizer
import SerreUniformitySiegelAndNonSplitCartan.SusCExceptional
import SerreUniformitySiegelAndNonSplitCartan.SusWeilGraphs
import SerreUniformitySiegelAndNonSplitCartan.SusSObstruction
import SerreUniformitySiegelAndNonSplitCartan.SusSReduction
import SerreUniformitySiegelAndNonSplitCartan.SusGRibet
import SerreUniformitySiegelAndNonSplitCartan.SusDLines

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix Symplectic
open scoped MatrixGroups

theorem subgroupInvariants {K : Type} [Field K] [Finite K] [NeZero (2 : K)]
    (u : K) [Fact (¬ IsSquare u)] :
    (Cartan.borel K).index = Nat.card K + 1 ∧
    (Subgroup.normalizer (Cartan.split K : Set (GL (Fin 2) K))).index * 2 =
        Nat.card K * (Nat.card K + 1) ∧
    (Subgroup.normalizer (Cartan.torus u : Set (GL (Fin 2) K))).index * 2 =
        Nat.card K * (Nat.card K - 1) ∧
    IsCyclic (Cartan.restrictedDet u).ker ∧
    Nat.card (Cartan.restrictedDet u).ker = Nat.card K + 1 ∧
    Nat.card (Set.range fun a : {z : Cartan.torus u // Cartan.restrictedDet u z = -1} =>
      graphOf a.val.val) = Nat.card K + 1 :=
  ⟨Cartan.borel_index, Cartan.split_normalizer_index, Cartan.nonsplit_normalizer_index,
    Cartan.norm_one_cyclic u, Cartan.norm_one_order u, stableGraphCard u⟩

theorem algebraicCore (p : Nat.Primes) (hp : 5 ≤ p.val) :
    (∀ J : Subgroup (ResidualGroup p), p.val ∣ Nat.card J →
      ¬ FullSpecial J → StableLine p J) ∧
    Nat.card (Anti p) = p.val + 1 ∧
    p.val + 1 ≤ Nat.card (Genuine p) + 2 ∧
    (∀ a : ResidualGroup p, GeneralLinearGroup.det a = -1 →
      ∀ z : Coordinates (ZMod p.val) × Coordinates (ZMod p.val),
      (∀ y ∈ graphOf a, productForm weil weil 1 1 z y = 0) ↔ z ∈ graphOf a) ∧
    IsSimpleGroup PSL(2, ZMod p.val) ∧ commutator SL(2, ZMod p.val) = ⊤ ∧
    ((∃ T : Quad (ZMod p.val) →ₗ[ZMod p.val] Quad (ZMod p.val),
      commutesKlingen T ∧ antiFour T) ↔ p.val % 4 ≠ 3) ∧
    LocalCommutators :=
  ⟨fun _ => wild_line, antiCard p, parameterLower p, exactGraph, (Adelic.quasiSimple hp).1,
    (Adelic.quasiSimple hp).2, klingenAntiExists hp, smallCommutators⟩

/-- Joint finite-place openness and residual hypotheses imply a concrete
finite index, without assuming any large-prime product image. -/
theorem adelicCore (H : Subgroup IntegralGroup) {P d : ℕ} (hp : 5 ≤ P)
    (full : ∀ p : Nat.Primes, P < p.val → FullSpecial (H.map (residual p)))
    (closed : CongruenceClosed H) (e : Nat.Primes → ℕ) (he : ∀ p ∈ lowPrimes P, 0 < e p)
    (finitePart : ∀ g : IntegralGroup, (∀ p ∈ lowPrimes P, reduction p (e p) g = 1) →
      ∃ h ∈ H, ∀ p ∈ lowPrimes P, h p = g p)
    (det : 0 < (H.map determinant).index ∧ (H.map determinant).index ≤ d) :
    H.FiniteIndex ∧ H.index ≤ indexBound d (lowPrimes P) (fun p => 2 * e p) := by
  obtain ⟨hpos, hbound⟩ := largeSmallProduct smallCommutators H hp full closed e he finitePart det
  exact ⟨Subgroup.finiteIndex_iff.mpr hpos.ne', hbound⟩

end SerreUniformitySiegelAndNonSplitCartan
