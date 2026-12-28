module

public import SingmasterPascalAndErdosMoserSystems.SpmEmProduct
public import SingmasterPascalAndErdosMoserSystems.SpmEmCorrection
public import SingmasterPascalAndErdosMoserSystems.SpmEmCutoff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem moser_primes {m : ℕ} (hm : 3 < m) : ∀ p ∈ moserPrimes m, Nat.Prime p := by
  rw [← support hm]
  exact fun _ hp => (Nat.mem_primeFactors.mp hp).1

theorem Solution.raise_bound {m k d : ℕ} (h : Solution m k) (hm : 3 < m)
    (hd : 7 / 4 + (d : ℚ) / 64 < weight (moserPrimes m)) :
    64 ^ (d + 1) * 3 < m ^ 4 := by
  have ht := weight_cut (moser_primes hm) (b := 64) (by decide)
  have hc : (d : ℚ) < ((tailSet (moserPrimes m) 64).card : ℚ) := by
    linarith [small_weight]
  have hnat : d + 1 ≤ (tailSet (moserPrimes m) 64).card := by exact_mod_cast hc
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 64) hnat
  exact lt_of_le_of_lt (Nat.mul_le_mul_right 3
    (hpow.trans (product_cut (moser_primes hm) 64))) (h.product_lt hm)

theorem Solution.initial {m k : ℕ} (h : Solution m k) (hm : 3 < m) : 10 ^ 22 < m := by
  have hx : 64 ^ (48 + 1) * 3 < m ^ 4 := h.raise_bound hm (d := 48)
    (by push_cast; linarith [h.coarse hm])
  by_contra! hle
  exact (by decide : ¬ (10 ^ 22 : ℕ) ^ 4 > 64 ^ (48 + 1) * 3)
    (lt_of_lt_of_le hx (Nat.pow_le_pow_left hle 4))

theorem Solution.threshold {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    79 / 25 < weight (reduced m).primeFactors := by
  rw [h.reduced_support hm]
  have hmil : 1000 < m := lt_trans (by decide : 1000 < (10 : ℕ) ^ 22) (h.initial hm)
  have hmr : (1000 : ℚ) < m := by exact_mod_cast hmil
  have hc : (6 : ℚ) / (m - 1 : ℚ) ≤ 6 / 999 := by gcongr; linarith
  linarith [h.moser hm, correction_le (m := m) (by omega)]

theorem Solution.lower {m k : ℕ} (h : Solution m k) (hm : 3 < m) : 10 ^ 41 < m := by
  have ht := h.threshold hm
  rw [h.reduced_support hm] at ht
  have hx : 64 ^ (90 + 1) * 3 < m ^ 4 := h.raise_bound hm (d := 90) (by push_cast; linarith)
  by_contra! hle
  exact (by decide : ¬ (10 ^ 41 : ℕ) ^ 4 > 64 ^ (90 + 1) * 3)
    (lt_of_lt_of_le hx (Nat.pow_le_pow_left hle 4))

theorem Solution.many_primes {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    91 ≤ (reduced m).primeFactors.card := by
  have ht := h.threshold hm
  rw [h.reduced_support hm] at ht ⊢
  have hc := weight_cut (moser_primes hm) (b := 64) (by decide)
  have hc' : 90 < ((tailSet (moserPrimes m) 64).card : ℚ) := by linarith [small_weight]
  have hc'' : 90 < (tailSet (moserPrimes m) 64).card := by exact_mod_cast hc'
  exact Nat.le_trans hc'' (Finset.card_le_card (Finset.filter_subset _ _))

end Spm.Em
