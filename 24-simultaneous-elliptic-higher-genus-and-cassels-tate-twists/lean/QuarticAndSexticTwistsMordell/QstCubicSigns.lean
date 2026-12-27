module
public import QuarticAndSexticTwistsMordell.QstCubicUnits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-- The sign law in the parameter of the sum of two cubes.
The prime two is included exactly once when it divides the parameter. -/
def cubicSign (n : ℕ) : ℤ :=
  cubicNine n * ∏ p ∈ n.primeFactors, signBit (p % 3 == 2)

lemma cubic_large_exponent {n : ℕ} (hn : PowerFree 3 n) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    k.natAbs.factorization p = 2 * n.factorization p := by
  have hn' : n ≠ 0 := by exact_mod_cast hn.1
  have hv := cubic_scale_val hn' he p
  rw [cubic_v432, ite_eq_right (show p ≠ 2 by omega), ite_eq_right (show p ≠ 3 by omega)] at hv
  have hl := cubic_n_lt hn hp
  omega

lemma cubic_prime_support {n : ℕ} (hn : PowerFree 3 n) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) :
    k.natAbs.primeFactors.filter (fun p => 5 ≤ p) = n.primeFactors.filter (fun p => 5 ≤ p) := by
  have hn' : n ≠ 0 := by exact_mod_cast hn.1
  have hk := Int.natAbs_ne_zero.mpr (cubic_scale_nonzero hn' he).1.ne
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  by_cases hp : p.Prime
  · by_cases hp5 : 5 ≤ p
    · rw [hp.dvd_iff_one_le_factorization hk, hp.dvd_iff_one_le_factorization hn',
        cubic_large_exponent hn he hp hp5]
      simp only [hp, hp5, and_true, true_and]
      omega
    · simp [hp5]
  · simp [hp]

lemma cubic_large_product {n : ℕ} (hn : PowerFree 3 n) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) :
    (∏ p ∈ k.natAbs.primeFactors, if p < 5 then 1 else sexticLarge p (k.natAbs.factorization p)) =
      ∏ p ∈ n.primeFactors with 5 ≤ p, signBit (p % 3 == 2) := by
  rw [← cubic_prime_support hn he, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hp', hpd, hkn⟩ := Nat.mem_primeFactors.mp hp
  by_cases h : p < 5
  · simp [h, h.not_ge]
  rw [ite_eq_right h, ite_eq_left (not_lt.mp h)]
  have hval := cubic_large_exponent hn he hp' (not_lt.mp h)
  have h₁ := (hp'.dvd_iff_one_le_factorization hkn).mp hpd
  have h₂ := cubic_n_lt hn hp'
  have : k.natAbs.factorization p = 2 ∨ k.natAbs.factorization p = 4 := by omega
  rcases this with hv | hv <;> rw [hv] <;> rfl

lemma cubic_parameter_product {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, signBit (p % 3 == 2)) =
      (if 2 ∣ n then -1 else 1) * ∏ p ∈ n.primeFactors with 5 ≤ p, signBit (p % 3 == 2) := by
  have htwo : (if 2 ∣ n then (-1 : ℤ) else 1) =
      ∏ p ∈ n.primeFactors, if p = 2 then (-1 : ℤ) else 1 := by
    rw [Finset.prod_ite_eq']
    simp [Nat.mem_primeFactors, hn, Nat.prime_two]
  rw [htwo, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp).1
  by_cases h5 : 5 ≤ p
  · have h2 : p ≠ 2 := by omega
    simp [h2, h5]
  · have h2 := h.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) h
    have hh : p = 2 ∨ p = 3 := by omega
    rcases hh with hh | hh <;> rw [hh] <;> decide

/-- The exact product identity, with any integral choice of sixth-power scaling. -/
theorem cubic_sign_bridge {n : ℕ} (hn : PowerFree 3 n) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) (hk : PowerFree 6 k) :
    sexticSign k = cubicSign n := by
  have hn' : n ≠ 0 := by exact_mod_cast hn.1
  rw [sexticSign, cubic_sign_two hn he hk, cubic_sign_three hn he hk, cubic_large_product hn he,
    cubicSign, cubic_parameter_product hn']
  ring

theorem cubic_bridge {n : ℕ} (hn : PowerFree 3 n) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) (hk : PowerFree 6 k) :
    sIso k (if n = 1 then 3 else if n = 2 then 2 else 1) ∧ sexticSign k = cubicSign n :=
  ⟨cubic_torsion hn he hk, cubic_sign_bridge hn he hk⟩

end QuarticAndSexticTwistsMordell

