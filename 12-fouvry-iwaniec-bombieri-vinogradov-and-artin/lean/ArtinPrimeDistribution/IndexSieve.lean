import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.IndexSieve

/-- The local rejection test on a cyclic quotient of order equal to the index. -/
def pass (s : Finset ℕ) (i : ℕ) : ℚ :=
  ∏ p ∈ s, if p ∣ i then 0 else 1

theorem all_tests (i : ℕ) (hi : 0 < i) :
    pass i.primeFactors i = if i = 1 then 1 else 0 := by
  by_cases h : i = 1
  · simp [h, pass]
  · rw [ite_eq_right h]
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    exact Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp, hd, hi.ne'⟩) (ite_eq_left hd)

/-- Finite inclusion and exclusion, including the empty split set. -/
theorem split_expansion (s : Finset ℕ) (i : ℕ) :
    pass s i =
      ∑ t ∈ s.powerset, ∏ p ∈ t, (if p ∣ i then (-1 : ℚ) else 0) := by
  let f (p : ℕ) : ℚ := if p ∣ i then -1 else 0
  have h (p : ℕ) : (if p ∣ i then (0 : ℚ) else 1) = f p + 1 := by
    unfold f
    split <;> norm_num
  unfold pass
  simp_rw [h]
  rw [Finset.prod_add]
  simp [f]

/-- The absolute change of the sieve is at most the number of newly failing tests. -/
theorem union_cost (s t : Finset ℕ) (i : ℕ) :
    |pass s i - pass (s ∪ t) i| ≤ ∑ p ∈ t, (if p ∣ i then (1 : ℚ) else 0) := by
  by_cases h : ∃ p ∈ s, p ∣ i
  · obtain ⟨p, hp, hd⟩ := h
    have z (u : Finset ℕ) (hu : p ∈ u) : pass u i = 0 :=
      Finset.prod_eq_zero hu (ite_eq_left hd)
    simp [z s hp, z (s ∪ t) (Finset.mem_union_left _ hp)]
  push Not at h
  have hs : pass s i = 1 := Finset.prod_eq_one fun p hp => ite_eq_right (h p hp)
  by_cases hu : ∃ p ∈ t, p ∣ i
  · obtain ⟨p, hp, hd⟩ := hu
    have ht : pass (s ∪ t) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_union_right _ hp) (ite_eq_left hd)
    have he := Finset.single_le_sum (f := fun l => if l ∣ i then (1 : ℚ) else 0)
      (fun _ _ => by split <;> norm_num) hp
    simpa [hs, ht, hd] using he
  push Not at hu
  have ht : pass (s ∪ t) i = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    exact ite_eq_right ((Finset.mem_union.mp hp).elim (h p) (hu p))
  simp [hs, ht]

/-- A short relation forces a small multiple of the order. -/
theorem small_order {p i l t : ℕ} (hl : l ∣ i) (h : p - 1 = i * t)
    (hi : 0 < i) : l * t ≤ p - 1 := by
  rw [h]
  exact Nat.mul_le_mul (Nat.le_of_dvd hi hl) (le_of_eq rfl : t ≤ t)

end ArtinPrimeDistribution.IndexSieve
