import SerreUniformitySiegelAndNonSplitCartan.SusMIsolation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
open scoped MatrixGroups commutatorElement

theorem marginalIntegral (H : Subgroup IntegralGroup) {P d : ℕ} (hp : 5 ≤ P)
    (full : ∀ p : Nat.Primes, P < p.val → FullSpecial (H.map (residual p)))
    (closed : CongruenceClosed H) (e : Nat.Primes → ℕ) (he : ∀ p ∈ lowPrimes P, 0 < e p)
    (marg : ∀ p ∈ lowPrimes P, Marginal H p (e p))
    (det : 0 < (H.map determinant).index ∧ (H.map determinant).index ≤ d) :
    0 < H.index ∧ H.index ≤
      indexBound d (lowPrimes P) (fun p => 2 * rootDepth (lowPrimes P) e p) := by
  apply integralIndex H _ _ det
  intro g dg hg
  have hl : ∀ p ∈ lowPrimes P, supportedLift H (lowPrimes P) p (g p) := by
    intro p h
    have dd : GeneralLinearGroup.det (g p) = 1 := congrFun dg p
    have hd : 0 < rootDepth (lowPrimes P) e p := by
      have := he p h
      unfold rootDepth
      omega
    have a : Pi.mulSingle p (g p) ∈ H := by
      apply rootGenerated hd H _ _ _ dd (hg p h)
      · exact fun z => specialRoot hp full closed (he p h) z upperStep upperPowers
          (upperSource (he p h) (marg p h)) h
      · exact fun z => specialRoot hp full closed (he p h) z lowerStep lowerPowers
          (lowerSource (he p h) (marg p h)) h
    refine ⟨_,a,?_,Pi.mulSingle_eq_same p _,fun _ _ hne => Pi.mulSingle_eq_of_ne hne _⟩
    funext q
    change GeneralLinearGroup.det ((Pi.mulSingle p (g p) : IntegralGroup) q) = 1
    by_cases hqp : q = p
    · subst q
      rw [Pi.mulSingle_eq_same, dd]
    · rw [Pi.mulSingle_eq_of_ne hqp,map_one]
  obtain ⟨a,ha,da,ea⟩ := assembleSupported _ H g hl
  have ht : a⁻¹ * g ∈ H := by
    apply tailInclusion H hp full closed
    · rw [map_mul,map_inv,da,dg,inv_one,one_mul]
    · intro q hq
      rw [Pi.mul_apply,Pi.inv_apply,ea q hq,inv_mul_cancel]
  simpa using H.mul_mem ha ht

end SerreUniformitySiegelAndNonSplitCartan
