import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.SignedTruncation

def term (D : ℕ) (t : Finset ℕ) : ℚ :=
  if (∏ p ∈ t, p) ≤ D then (-1 : ℚ)^t.card else 0

def boundary (D : ℕ) (t : Finset ℕ) : ℚ :=
  if D < (∏ p ∈ t, p) ∧ (∏ p ∈ t, p) ≤ D^2 then 1 else 0

/-- Pair subsets differing at one prime. Only products crossing the cutoff remain. -/
theorem pair (D p : ℕ) (t : Finset ℕ) (hp : p ∉ t) (h : 1 ≤ p ∧ p ≤ D) :
    |term D t + term D (insert p t)| ≤ boundary D (insert p t) := by
  unfold term boundary
  rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ]
  by_cases hc : (∏ q ∈ t, q) ≤ D
  · rw [ite_eq_left hc]
    by_cases hd : p * (∏ q ∈ t, q) ≤ D
    · simp [hd, not_lt.mpr hd]
    · have hu : p * (∏ q ∈ t, q) ≤ D^2 := by
        rw [sq]
        exact Nat.mul_le_mul h.2 hc
      simp [hd, lt_of_not_ge hd, hu, abs_pow]
  · have hd : ¬ p * (∏ q ∈ t, q) ≤ D := by
      exact fun hh => hc ((Nat.le_mul_of_pos_left _ h.1).trans hh)
    rw [ite_eq_right hc, ite_eq_right hd]
    split <;> norm_num

/-- Here s consists of the small prime divisors of the index. -/
theorem truncation (D : ℕ) (s : Finset ℕ) (hD : 1 ≤ D)
    (hs : ∀ p ∈ s, 1 ≤ p ∧ p ≤ D) :
    |(if s = ∅ then 1 else 0 : ℚ) - ∑ t ∈ s.powerset, term D t| ≤
      ∑ t ∈ s.powerset, boundary D t := by
  induction s using Finset.induction_on with
  | empty => simp [term, boundary, hD]
  | @insert p s hp _ =>
    rw [ite_eq_right (Finset.insert_nonempty p s).ne_empty, zero_sub, abs_neg,
      Finset.sum_powerset_insert hp, Finset.sum_powerset_insert hp,
      ← Finset.sum_add_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hn : 0 ≤ ∑ t ∈ s.powerset, boundary D t := by
      apply Finset.sum_nonneg
      intro t _
      unfold boundary
      split <;> norm_num
    apply le_add_of_nonneg_of_le hn
    apply Finset.sum_le_sum
    intro t ht
    exact pair D p t (fun hpt => hp (Finset.mem_powerset.mp ht hpt))
      (hs p (Finset.mem_insert_self _ _))

/-- The unsieved large-prime event is paid only once, independently of the
number of divisors of the index. -/
theorem total (D : ℕ) (s : Finset ℕ) (hD : 1 ≤ D)
    (hs : ∀ p ∈ s, 1 ≤ p ∧ p ≤ D) (large : Prop) [Decidable large] :
    |(if s = ∅ ∧ ¬large then 1 else 0 : ℚ) - ∑ t ∈ s.powerset, term D t| ≤
      (if large then 1 else 0 : ℚ) + ∑ t ∈ s.powerset, boundary D t := by
  apply (abs_sub_le _ (if s = ∅ then 1 else 0 : ℚ) _).trans
  apply add_le_add _ (truncation D s hD hs)
  by_cases hl : large <;> by_cases hz : s = ∅ <;> norm_num [hl, hz]

end ArtinPrimeDistribution.SignedTruncation
