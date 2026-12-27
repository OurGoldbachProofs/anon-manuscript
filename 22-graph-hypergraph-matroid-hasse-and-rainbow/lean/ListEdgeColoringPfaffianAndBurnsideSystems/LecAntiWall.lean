import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiExtract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Anti

variable {m p : ℕ}

/-- The pair multiplicity alone kills the antidiagonal sum once a prime
power with exponent at least two replaces the prime order. -/
theorem prime_power_zero [Fact p.Prime] (ho : Odd p) {k : ℕ} (hk : 2 ≤ k)
    (d : I ((p ^ k - 1) / 2) ≃ Fin (2 * ((p ^ k - 1) / 2))) :
    (∑ σ, term (p := p) d σ) = 0 := by
  have hp : p.Prime := Fact.out
  have h3 : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  have hsq := Nat.pow_le_pow_right hp.pos hk
  rw [pow_two] at hsq
  have hb := Nat.mul_le_mul_left p h3
  by_contra h
  have lt := ((anti_nonzero_iff d).mp h).1
  omega

/-- The ordinary descending factorials give a second, earlier obstruction.
Even the longest derivative alone contains a multiple of p. -/
theorem fall_zero_iff [Fact p.Prime] : fallProduct m p = 0 ↔ p ≤ 2 * m := by
  have hp : p.Prime := Fact.out
  constructor
  · intro h
    by_contra hlt
    apply absurd h
    apply Finset.prod_ne_zero_iff.mpr
    intro j _ hj
    have hd : p ∣ (2 * m).descFactorial j.val := (ZMod.natCast_eq_zero_iff _ _).mp hj
    apply hlt
    apply hp.dvd_factorial.mp
    rw [← Nat.factorial_mul_descFactorial j.isLt.le]
    exact dvd_mul_of_dvd_right hd _
  intro h
  have hp2 := hp.two_le
  let j : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  apply (ZMod.natCast_eq_zero_iff _ p).mpr
  have hf := hp.dvd_factorial.mpr h
  rw [← Nat.factorial_mul_descFactorial j.isLt.le,
    show 2 * m - j.val = 1 by dsimp [j]; omega, Nat.factorial_one, one_mul] at hf
  exact hf

/-- This entire differentiated polynomial is zero, before coefficient
extraction. This says nothing about the integer unweighted count. -/
theorem differentiated_zero [Fact p.Prime] (h : p ≤ 2 * m) (d : I m ≃ Fin (2 * m)) :
    (∑ σ, coef p d σ * ∏ i, (((2 * m).descFactorial (power d σ i) :
      MvPolynomial (I m) (ZMod p)) * base p i ^ (2 * m - power d σ i))) = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  rw [separated, fall_zero_iff.mpr h, zero_mul, map_zero, zero_mul]

end Lec.Anti
