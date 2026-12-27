import SerreUniformitySiegelAndNonSplitCartan.SusMCost
import SerreUniformitySiegelAndNonSplitCartan.SusMSeparate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
open scoped MatrixGroups commutatorElement

theorem productBudget {P : ℕ} (hp : 5 ≤ P) (e : Nat.Primes → ℕ)
    (he : ∀ p ∈ lowPrimes P, 0 < e p) :
    (4^8 * ∏ p ∈ lowPrimes P, (p.val ^ e p)^40) ≤
      ∏ p ∈ lowPrimes P, (slSize p (e p)).factorial := by
  let a : Nat.Primes := ⟨2,by decide⟩
  let b : Nat.Primes := ⟨3,by decide⟩
  let c : Nat.Primes := ⟨5,by decide⟩
  let S := lowPrimes P
  let T := ((S.erase a).erase b).erase c
  have ha : a ∈ S := lowSpec.mpr (le_trans (by decide : a.val ≤ 5) hp)
  have hb : b ∈ S := lowSpec.mpr (le_trans (by decide : b.val ≤ 5) hp)
  have hc : c ∈ S := lowSpec.mpr hp
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨fun h => (by decide : (3 : ℕ) ≠ 2) (congrArg Subtype.val h),hb⟩
  have hc' : c ∈ (S.erase a).erase b :=
    Finset.mem_erase.mpr ⟨fun h => (by decide : (5 : ℕ) ≠ 3) (congrArg Subtype.val h),Finset.mem_erase.mpr ⟨fun h => (by decide : (5 : ℕ) ≠ 2) (congrArg Subtype.val h),hc⟩⟩
  let f := fun p : Nat.Primes => (p.val ^ e p)^40
  let g := fun p : Nat.Primes => (slSize p (e p)).factorial
  have split (u : Nat.Primes → ℕ) :
      (∏ p ∈ S, u p) = u a * (u b * (u c * ∏ p ∈ T, u p)) := by
    unfold T
    rw [Finset.mul_prod_erase _ _ hc', Finset.mul_prod_erase _ _ hb',
      Finset.mul_prod_erase _ _ ha]
  have tail : (∏ p ∈ T, f p) ≤ ∏ p ∈ T, g p := by
    apply Finset.prod_le_prod
    intro p h
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp h
    obtain ⟨h₃,h₄⟩ := Finset.mem_erase.mp h₂
    obtain ⟨h₅,h₆⟩ := Finset.mem_erase.mp h₄
    have hn : 7 ≤ p.val := by
      have x : p.val ≠ 2 := fun j => h₅ (Subtype.ext j)
      have y : p.val ≠ 3 := fun j => h₃ (Subtype.ext j)
      have z : p.val ≠ 5 := fun j => h₁ (Subtype.ext j)
      have w : p.val ≠ 4 := fun j => (by decide : ¬ Nat.Prime 4) (j ▸ p.property)
      have t : p.val ≠ 6 := fun j => (by decide : ¬ Nat.Prime 6) (j ▸ p.property)
      have := p.property.two_le
      omega
    exact powerBudget _ (hn.trans (Nat.le_self_pow (he _ h₆).ne' _))
  change 4^8 * (∏ p ∈ S, f p) ≤ ∏ p ∈ S, g p
  rw [split f, split g]
  have ra : f a ≤ 6^40 * g a := reserveBudget _ _ (he a ha)
  have rb : f b ≤ 6^40 * g b := reserveBudget _ _ (he b hb)
  have rc : 4^8 * 6^40 * 6^40 * f c ≤ g c := fiveBudget c rfl _ (he c hc)
  calc
    _ ≤ 4^8 * (6^40 * g a * (6^40 * g b * (f c * ∏ p ∈ T, g p))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ra (Nat.mul_le_mul rb (Nat.mul_le_mul_left _ tail)))
    _ = g a * (g b * (4^8 * 6^40 * 6^40 * f c * ∏ p ∈ T, g p)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ rc))

/-- Each small projection need only contain its own special-linear kernel.
No hypothesis about independence of the small places is made. -/
theorem marginalFactorial (H : Subgroup IntegralGroup) {P d : ℕ} (hp : 5 ≤ P)
    (full : ∀ p : Nat.Primes, P < p.val → FullSpecial (H.map (residual p)))
    (closed : CongruenceClosed H) (e : Nat.Primes → ℕ) (he : ∀ p ∈ lowPrimes P, 0 < e p)
    (marg : ∀ p ∈ lowPrimes P, Marginal H p (e p))
    (det : 0 < (H.map determinant).index ∧ (H.map determinant).index ≤ d) :
    H.FiniteIndex ∧ H.index ≤ factorialBound d P e := by
  obtain ⟨pos, bound⟩ := marginalIntegral H hp full closed e he marg det
  refine ⟨Subgroup.finiteIndex_iff.mpr pos.ne', bound.trans (Nat.mul_le_mul_left d ?_)⟩
  have j := (polynomialCost _ e he).trans (productBudget hp e he)
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort (lowPrimes P) (fun q => (slSize q (e q)).factorial)] at j
  exact j

end SerreUniformitySiegelAndNonSplitCartan
