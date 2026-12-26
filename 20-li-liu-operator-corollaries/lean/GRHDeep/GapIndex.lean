module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section

/-- The first gap is the one from 2 to 3. -/
def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

/-- Indices of all gaps whose left endpoint is at most the real cutoff. -/
def primeIndices (X : ℝ) : Finset ℕ :=
  (Finset.range (⌊X⌋₊ + 1)).filter (fun n => (Nat.nth Nat.Prime n : ℝ) ≤ X)

/-- Long gaps include equality at both the cutoff and the length threshold. -/
def longGaps (X H : ℝ) : Finset ℕ :=
  (primeIndices X).filter (fun n => H ≤ (primeGap n : ℝ))

theorem nth_prime (n : ℕ) : (Nat.nth Nat.Prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

theorem primeGap_pos (n : ℕ) : 0 < primeGap n :=
  Nat.sub_pos_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) n.lt_succ_self)

theorem primeGap_cast (n : ℕ) : (primeGap n : ℝ) =
    (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n :=
  Nat.cast_sub ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone n.le_succ)

/-- Minimality of the next prime, independent of any analytic hypothesis. -/
theorem next_prime_le {p n : ℕ} (hp : p.Prime) (h : Nat.nth Nat.Prime n < p) :
    Nat.nth Nat.Prime (n + 1) ≤ p := by
  have h' : n < Nat.count Nat.Prime p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
      (by rwa [Nat.nth_count hp])
  exact ((Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr h').trans_eq (Nat.nth_count hp)

/-- Bertrand's postulate bounds the summation range even for the last gap. -/
theorem primeGap_le (n : ℕ) : primeGap n ≤ Nat.nth Nat.Prime n := by
  obtain ⟨p, hp, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul _ (nth_prime n).ne_zero
  have h := next_prime_le hp hlo
  unfold primeGap
  omega

theorem mem_primeIndices {n : ℕ} {X : ℝ} :
    n ∈ primeIndices X ↔ (Nat.nth Nat.Prime n : ℝ) ≤ X := by
  rw [primeIndices, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact and_iff_right_of_imp fun hx =>
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n).trans (Nat.le_floor hx)

theorem mem_longGaps {n : ℕ} {X H : ℝ} :
    n ∈ longGaps X H ↔ (Nat.nth Nat.Prime n : ℝ) ≤ X ∧ H ≤ (primeGap n : ℝ) := by
  rw [longGaps, Finset.mem_filter, mem_primeIndices]

end
end GRHDeep
