module

public import SingmasterPascalAndErdosMoserSystems.SpmEmPrimary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem Primary.extend {n : ℕ} (h : Primary n) (hp : (n + 1).Prime) : Primary (n * (n + 1)) := by
  have hn := h.1
  have hnot : n + 1 ∉ n.primeFactors :=
    fun hd => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.mem_primeFactors.mp hd).2.1
  have hsum : weight (n * (n + 1)).primeFactors =
      weight n.primeFactors + 1 / (n + 1 : ℚ) := by
    rw [Nat.primeFactors_mul (by omega) (by omega), hp.primeFactors, Finset.union_comm,
      Finset.singleton_union, weight, Finset.sum_insert hnot, weight, add_comm, Nat.cast_add,
      Nat.cast_one]
  refine ⟨by nlinarith, ?_⟩
  rw [hsum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_assoc,
    show (1 : ℚ) / (n + 1 : ℚ) + 1 / ((n : ℚ) * (n + 1 : ℚ)) = 1 / (n : ℚ) by
      have hn' : (0 : ℚ) < n := by positivity
      field_simp]
  exact h.2

theorem primary_two : Primary 2 := by
  norm_num [Primary, Nat.prime_two.primeFactors, weight]

theorem primary_six : Primary 6 := primary_two.extend Nat.prime_three

theorem primary_fortytwo : Primary 42 := primary_six.extend (by norm_num)

theorem primary_1806 : Primary 1806 := primary_fortytwo.extend (by norm_num)

theorem giuga_thirty : Giuga 30 := by
  refine giuga_of_eq (by decide) (by norm_num) ?_
  rw [numerator, show (30 : ℕ).primeFactors = {2, 3, 5} by
    rw [show (30 : ℕ) = 2 * (3 * 5) by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors, (show Nat.Prime 5 by norm_num).primeFactors]
    simp; decide]
  norm_num

end Spm.Em
