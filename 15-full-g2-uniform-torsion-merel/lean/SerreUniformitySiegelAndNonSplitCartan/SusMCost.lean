import SerreUniformitySiegelAndNonSplitCartan.SusMWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
open scoped MatrixGroups commutatorElement

theorem primePartProduct (S : Finset Nat.Primes) (m : ℕ) :
    (∏ p ∈ S, p.val ^ m.factorization p.val) ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (Nat.ordProj_dvd ..) ih
    refine Nat.Coprime.prod_right fun q hq =>
      Nat.Coprime.pow _ _ ((Nat.coprime_primes p.property q.property).mpr ?_)
    exact fun h => hp ((Subtype.ext h : p = q).symm ▸ hq)

theorem costCube (S : Finset Nat.Primes) (e : Nat.Primes → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    residualCost S ≤ (∏ p ∈ S, p.val ^ e p)^3 := by
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod fun p hp => ?_
  rw [Adelic.slCard]
  exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
    (by rw [show p.val * p.val^2 = p.val^3 by ring]
        exact Nat.pow_le_pow_left (Nat.le_self_pow (he p hp).ne' _) _)

theorem polynomialCost (S : Finset Nat.Primes) (e : Nat.Primes → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    (∏ p ∈ S, slSize p (2 * rootDepth S e p)) ≤
      4^8 * ∏ p ∈ S, (p.val ^ e p)^40 := by
  have ht : ∀ p ∈ S, slSize p (2 * rootDepth S e p) ≤
      ((p.val ^ e p)^2 * p.val ^ loss S p)^8 := by
    intro p hp
    have h : 0 < 2 * rootDepth S e p := by unfold rootDepth; have := he p hp; omega
    have hn := p.property.two_le.trans (Nat.le_self_pow h.ne' _)
    refine (chartBounds _ hn).2.trans ?_
    rw [mul_comm 2, pow_mul, ← pow_mul, rootDepth, pow_add, Nat.mul_comm 2, pow_mul]
    ring_nf
    exact le_rfl
  have hw : (∏ p ∈ S, p.val ^ loss S p) ≤ 4 * (∏ p ∈ S, p.val ^ e p)^3 :=
    (Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 4) (costPos S))
      (primePartProduct S _)).trans (Nat.mul_le_mul_left 4 (costCube S e he))
  refine (Finset.prod_le_prod ht).trans ?_
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hw) 8).trans (by ring_nf; exact le_rfl)

theorem powerBudget (n : ℕ) (hn : 7 ≤ n) : n^40 ≤ (Nat.card SL(2,ZMod n)).factorial := by
  refine (factorialLast n 40).trans (Nat.factorial_le (le_trans ?_ (chartBounds n (by omega)).1))
  nlinarith

theorem reserveBudget (p : Nat.Primes) (k : ℕ) (_hk : 0 < k) :
    (p.val ^ k)^40 ≤ 6^40 * (slSize p k).factorial := by
  by_cases h : 7 ≤ p.val ^ k
  · exact (powerBudget _ h).trans (Nat.le_mul_of_pos_left _ (by decide))
  exact (Nat.pow_le_pow_left (by omega : p.val ^ k ≤ 6) 40).trans
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

theorem fiveBudget (p : Nat.Primes) (hp : p.val = 5) (k : ℕ) (hk : 0 < k) :
    4^8 * 6^40 * 6^40 * (p.val ^ k)^40 ≤ (slSize p k).factorial := by
  by_cases h : k = 1
  · subst k
    unfold slSize
    rw [pow_one, Adelic.slCard, hp]
    decide
  have hn : 25 ≤ p.val^k := by
    rw [hp]
    exact Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ k by omega)
  generalize hm : p.val ^ k = n at *
  unfold slSize
  rw [hm]
  calc
    _ ≤ n^8 * n^40 * n^40 * n^40 := by
      gcongr <;> omega
    _ = n^128 := by ring
    _ ≤ _ := (factorialLast n 128).trans (Nat.factorial_le
      (le_trans (by nlinarith) (chartBounds n (by omega)).1))

end SerreUniformitySiegelAndNonSplitCartan
