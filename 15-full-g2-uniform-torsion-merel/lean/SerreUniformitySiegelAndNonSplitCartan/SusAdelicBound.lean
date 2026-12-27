import SerreUniformitySiegelAndNonSplitCartan.SusTailApproximation
import SerreUniformitySiegelAndNonSplitCartan.SusIndexProduct
import SerreUniformitySiegelAndNonSplitCartan.SusPrimeBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

def lowPrimes (P : ℕ) : Finset Nat.Primes :=
  (Finset.range (P + 1)).subtype Nat.Prime

theorem lowSpec {P : ℕ} {p : Nat.Primes} : p ∈ lowPrimes P ↔ p.val ≤ P := by
  change (⟨p.val,p.property⟩ : Subtype Nat.Prime) ∈ (Finset.range (P + 1)).subtype Nat.Prime ↔ p.val ≤ P
  rw [Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff]

theorem tailInclusion (H : Subgroup IntegralGroup) {P : ℕ} (hp : 5 ≤ P)
    (full : ∀ p : Nat.Primes, P < p.val → FullSpecial (H.map (residual p)))
    (closed : CongruenceClosed H)
    (g : IntegralGroup) (hg : determinant g = 1)
    (hs : ∀ q ∈ lowPrimes P, g q = 1) : g ∈ H := by
  apply closed
  intro T k hk
  obtain ⟨x, hx, _, he⟩ := finiteTail H P hp full k hk g hg
    (fun _ hq => hs _ (lowSpec.mpr hq)) T
  exact ⟨x,hx,he⟩

theorem largeSmallProduct (comm : LocalCommutators) (H : Subgroup IntegralGroup)
    {P d : ℕ} (hp : 5 ≤ P)
    (full : ∀ p : Nat.Primes, P < p.val → FullSpecial (H.map (residual p)))
    (closed : CongruenceClosed H) (e : Nat.Primes → ℕ) (he : ∀ p ∈ lowPrimes P, 0 < e p)
    (finitePart : ∀ g : IntegralGroup, (∀ p ∈ lowPrimes P, reduction p (e p) g = 1) →
      ∃ h ∈ H, ∀ p ∈ lowPrimes P, h p = g p)
    (det : 0 < (H.map determinant).index ∧ (H.map determinant).index ≤ d) :
    0 < H.index ∧ H.index ≤ indexBound d (lowPrimes P) (fun p => 2 * e p) := by
  apply integralIndex H _ _ det
  intro g hg hs
  obtain ⟨h,hh,hd,heq⟩ := comm _ e he H finitePart g hg hs
  have ht : h⁻¹ * g ∈ H := by
    apply tailInclusion H hp full closed
    · rw [map_mul, map_inv, hd, hg, inv_one, one_mul]
    · intro q hq
      rw [Pi.mul_apply, Pi.inv_apply, heq q hq, inv_mul_cancel]
  simpa using H.mul_mem hh ht

theorem adelicFromResidual {F : Set CurveDatum} {P d : ℕ} (hd : 0 < d)
    (hp : 5 ≤ P) (full : ResidualUniform F d P) (closed : CompactImage F)
    (small : FiniteLevelInput F) (comm : LocalCommutators) (det : WeilDeterminant F) :
    ∃ e : Nat.Primes → ℕ, (∀ p ∈ lowPrimes P, 0 < e p) ∧
    ∀ E ∈ F, degree E.base ≤ d → 0 < (imageOf E).index ∧
      (imageOf E).index ≤ indexBound d (lowPrimes P) (fun p => 2 * e p) := by
  obtain ⟨e, he, hs⟩ := small d hd (lowPrimes P)
  refine ⟨e, he, ?_⟩
  intro E hE hdE
  exact largeSmallProduct comm (imageOf E) hp (full E hE hdE) (closed E hE) e he
    (hs E hE hdE) ⟨(det E hE).1, (det E hE).2.trans hdE⟩

end SerreUniformitySiegelAndNonSplitCartan
