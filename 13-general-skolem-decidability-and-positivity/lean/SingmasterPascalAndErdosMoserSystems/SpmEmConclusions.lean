module

public import SingmasterPascalAndErdosMoserSystems.SpmEmDivisibility
public import SingmasterPascalAndErdosMoserSystems.SpmEmOmega
public import SingmasterPascalAndErdosMoserSystems.SpmEmBounds
public import SingmasterPascalAndErdosMoserSystems.SpmEmGrowth
public import SingmasterPascalAndErdosMoserSystems.SpmEmExamples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem Solution.no_prime_power {m k p e : ℕ} (h : Solution m k) (hm : 3 < m)
    (hp : p.Prime) (hd : p - 1 ∣ 120) : m ≠ p ^ e := by
  intro he
  have he' : e ≠ 0 := by rintro rfl; rw [pow_zero] at he; omega
  exact h.avoid hm hp (by rw [he]; exact dvd_pow_self _ he') (hd.trans (h.one_twenty hm))

theorem Solution.no_two_power {m k : ℕ} (h : Solution m k) (e : ℕ) : m ≠ 2 ^ e := by
  rcases le_or_gt m 3 with hm | hm
  · have h3 := ((small_iff hm).mp h).1
    intro he
    cases e with
    | zero => simp [h3] at he
    | succ e => rw [pow_succ] at he; omega
  exact h.no_prime_power hm Nat.prime_two (one_dvd _)

theorem Solution.large_exponent {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    10 ^ 40 < k := by
  have hb : (10 : ℝ) ^ 41 < m := by exact_mod_cast h.lower hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast h.1
  have ht := mul_lt_mul_of_pos_left Real.log_two_gt_d9 hm'
  have hk : (10 : ℝ) ^ 40 < k := by linarith [h.exponent_interval.1]
  exact_mod_cast hk

theorem Local.at_least_six {n k : ℕ} (h : Local n 1 k) (hn : 10 ^ 30 < n) :
    6 ≤ n.primeFactors.card := by
  by_contra! hc
  have hx := h.omega_bound (by decide)
  have hu : n ≤ 6 ^ (2 ^ 5) := by
    calc
      _ ≤ (n.primeFactors.card + 1) * n := by rw [add_mul, one_mul]; omega
      _ ≤ _ := hx.trans ((Nat.pow_le_pow_left (by omega : n.primeFactors.card + 1 ≤ 6)
        _).trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))))
  exact (by decide : ¬ (10 : ℕ) ^ 30 < 6 ^ (2 ^ 5)) (hn.trans_le hu)

theorem Solution.near_counts {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    6 ≤ (m - 1).primeFactors.card ∧ 6 ≤ (m + 1).primeFactors.card := by
  have ht := h.lower hm
  rw [← h.half_support]
  exact ⟨h.minus.at_least_six (by omega), h.plus.at_least_six (by omega)⟩

end Spm.Em
